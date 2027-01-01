module

public import SymPlGH.Core.MixedProbeProjectedPoint
public import SymPlGH.Problem.Marked.MarkedProbeRangeMarginal

/-!
# An anchored marked passage preserves the individual range

The placed projection, both transparent states and finite type on
the retained host suffice. Each whole probe block then preserves
the original range in its chosen host coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}
  {I D Y : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype Y] [DecidableEq Y]

local notation "Colour" => Fin l ⊕ Fin r

/-- The finite power condition for the transported range follows
from the actual mixed probe trace. The support on both cuts is
the very same projector, with no enlargement to a saturated host. -/
theorem keeps_of_placedAnchoredProbeRange
    (K : Matrix (Fin a → Colour) I ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (V : Matrix I Y ℂ) (iso : Vᴴ * V = 1)
    (T : Matrix (I × D) (D × I) ℂ) (tIso : Tᴴ * T = 1)
    (anchor : I → ℂ) (live : anchor ≠ 0) (anchored : (V * Vᴴ) *ᵥ anchor = anchor)
    (flip : ∀ j i, passageBlock T j i *ᵥ anchor = if j = i then anchor else 0)
    (unit : ∀ j, ∑ i, passageBlock T j i = 1)
    (Q : MarkedRectangularOperator R host host 0 0)
    (E : MarkedRectangularOperator R probe probe 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (q e g : P.field.K) (qLive : q ≠ 0) (eLive : e ≠ 0) (gLive : g ≠ 0)
    (readQ : Q.table.map embed = embed q • (K * (V * Vᴴ) * Kᴴ))
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readG : G.table.map embed = embed g • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    ∀ j i (x : Y → ℂ), ∃ y, passageBlock T j i *ᵥ (V *ᵥ x) = V *ᵥ y := by
  let P₀ := V * Vᴴ
  have adj : P₀.IsHermitian := by
    simp only [P₀, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have idem : IsIdempotentElem P₀ := by
    change (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ
    rw [Matrix.mul_assoc V Vᴴ, ← Matrix.mul_assoc Vᴴ V, iso, Matrix.one_mul]
  obtain ⟨H, readH⟩ := exists_placedProbeRangeMarginal K J kIso jIso P₀ T Q E G M embed conj
    compatible edge left right q e g readQ readE readG
  have nLive : embed (Fintype.card D : P.field.K) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scaleLive := mul_ne_zero ((map_ne_zero embed).mpr
    (mul_ne_zero gLive (mul_ne_zero (mul_ne_zero eLive qLive) ((map_ne_zero conj).mpr gLive)))) nLive
  have powers := H.finite_serialPowerRays_of_supportedRead embed K kIso (anchoredProjectionMarginal T P₀)
    _ (by rwa [map_mul]) readH finite
  let η : D → ℂ := fun _ => 1
  have ηLive : η ≠ 0 := fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty D›))
  have support := anchoredProjection_commute_of_two_units T P₀ tIso adj idem anchor η live ηLive anchored
    (probePassage_flip_point T anchor flip) (probePassage_flip_uniformUnit T unit) powers
  intro j i x
  refine ⟨passageBlock (restrictProbePassage V T) j i *ᵥ x, ?_⟩
  rw [Matrix.mulVec_mulVec, restrictProbePassage_block_slide_of_projection T V iso support,
    ← Matrix.mulVec_mulVec]

end SymPlGH.TwoSorted.MarkedRectangularOperator
