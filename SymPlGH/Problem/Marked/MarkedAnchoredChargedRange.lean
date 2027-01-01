module

public import SymPlGH.Core.MixedProbeProjectedPoint
public import SymPlGH.Problem.Marked.MarkedChargedRightRangeMarginal

/-!
# A placed charged passage preserves its anchored range

The two exact unit flips and the placed marginal identify the
projector after crossing. The trace closes the probe only. The
host keeps every original boundary current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}
  {hc : Fin a → R.PortCurrent} {pc : Fin b → R.PortCurrent}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]
local notation "Colour" => Fin l ⊕ Fin r

/-- Closing the probe gives finite powers on the retained host.
For a live anchored projection those powers force passage through
the same range on both ends. -/
theorem commute_of_placedAnchoredRange
    (K : Matrix (Fin a → Colour) I ℂ) (J : Matrix (Fin b → Colour) D ℂ)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (P₀ : Matrix I I ℂ) (adj : P₀.IsHermitian) (idem : IsIdempotentElem P₀)
    (T : Matrix (I × D) (D × I) ℂ) (tIso : Tᴴ * T = 1)
    (anchor : I → ℂ) (live : anchor ≠ 0) (anchored : P₀ *ᵥ anchor = anchor)
    (flip : ∀ j i, passageBlock T j i *ᵥ anchor = if j = i then anchor else 0)
    (unit : ∀ j, ∑ i, passageBlock T j i = 1)
    (Q : MarkedRectangularOperator R host host hc hc)
    (E : MarkedRectangularOperator R probe probe pc pc)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append pc hc) (Fin.append hc pc))
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ x y, embed (P.block x y ^ (M.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (M.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (q e g : ℂ) (qLive : q ≠ 0) (eLive : e ≠ 0) (gLive : g ≠ 0)
    (readQ : Q.table.map embed = q • (K * P₀ * Kᴴ))
    (readE : E.table.map embed = e • (J * Jᴴ))
    (readG : G.table.map embed = g • (orderedProductChart K J * T * (orderedProductChart J K)ᴴ))
    (close : ∀ U : MarkedRectangularOperator R (Fin.append host probe) (Fin.append host probe)
      (Fin.append hc pc) (Fin.append hc pc), ∃ H : MarkedRectangularOperator R host host hc hc,
      ∀ y x, H.table y x = ∑ z : Fin b → Colour, U.table (Fin.append y z) (Fin.append x z))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    T * ((1 : Matrix D D ℂ) ⊗ₖ P₀) = (P₀ ⊗ₖ (1 : Matrix D D ℂ)) * T := by
  have readMate : (G.adjoint M).table.map embed =
      star g • (orderedProductChart J K * Tᴴ * (orderedProductChart K J)ᴴ) := by
    rw [G.table_map_adjoint M embed edge left right,readG,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  obtain ⟨H, readH⟩ := exists_placedRangeMarginal_of_mate K J kIso jIso P₀ T Q E G (G.adjoint M)
    embed q e g (star g) readQ readE readG readMate close
  have mass : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scaleLive : g * ((e * q) * star g) * (Fintype.card D : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero gLive (mul_ne_zero (mul_ne_zero eLive qLive) (star_ne_zero.mpr gLive))) mass
  have powers := H.finite_serialPowerRays_of_supportedRead embed K kIso (anchoredProjectionMarginal T P₀)
    _ scaleLive readH finite
  let η : D → ℂ := fun _ => 1
  have ηLive : η ≠ 0 := fun zero => one_ne_zero (congrFun zero (Classical.choice ‹Nonempty D›))
  exact anchoredProjection_commute_of_two_units T P₀ tIso adj idem anchor η live ηLive anchored
    (probePassage_flip_point T anchor flip) (probePassage_flip_uniformUnit T unit) powers

end SymPlGH.TwoSorted.MarkedRectangularOperator
