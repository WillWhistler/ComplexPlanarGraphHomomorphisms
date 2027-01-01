module

public import SymPlGH.Problem.Native.NativeMixedProbeChannel
public import SymPlGH.Problem.Native.NativeSaturatedProbeCable

/-!
# Saturated probe preservation from actual placements

A current already composed with the common expectation has
its exact common atom rank. The literal mixed probe twirl and
its mate now provide the upper rank bound for the same current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical ComplexOrder

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Z] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart (physicalChannelNumbering colour)
local notation "η" => (fun _ : I => (1 : ℂ))

/-- Right absorption of the common expectation is the exact
saturation condition that forces full atom rank. -/
theorem saturatedKrausRank_eq_blockCount
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord hostWord)).Finite)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (native : NativeAnchoredChannel R hostWord pins embed (normalizedGramChannel U mass))
    (mate : NativeAnchoredChannel R hostWord pins embed (normalizedGramChannel U mass)ᴴ)
    (saturation : normalizedGramChannel U mass * C.expectation = normalizedGramChannel U mass) :
    (krausColumnFactor U).rank = C.split.blockCount := by
  obtain ⟨_,_,_,Q,_,_,rankQ,⟨c,cPos,read⟩,_,_⟩ :=
    C.exists_nativeSaturatedAtomProjection complete ‹Nonempty I› finite native mate
  rw [saturation] at read
  have chRank := congrArg Matrix.rank read
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (Complex.ofReal_ne_zero.mpr cPos.ne')),rankQ,adjacentChoiOperator_normalizedGramChannel,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (inv_ne_zero (Nat.cast_ne_zero.mpr positive.ne'))),Matrix.rank_self_mul_conjTranspose] at chRank
  have reflected : adjointAdjacentFactor U = (krausColumnFactor U)ᴴᵀ := by
    ext x z
    rfl
  rwa [reflected,Matrix.rank_transpose,Matrix.rank_conjTranspose] at chRank

/-- The mixed cable maps the whole native saturated current
onto itself with the probe on the other side. The starting
resources are actual probe identity and successive passage
placements and their exact scales. -/
theorem nativeSaturatedProbeCable_of_placement
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord hostWord)).Finite)
    (A B : Matrix (I×D) (D×I) ℂ)
    (aIso : Aᴴ*A = 1) (aCoiso : A*Aᴴ = 1) (bIso : Bᴴ*B = 1) (bCoiso : B*Bᴴ = 1)
    (aHerm : ∀ k i, (passageBlock A k i).IsHermitian)
    (hostUnitA : ∀ k i, passageBlock A k i *ᵥ η = if k = i then η else 0)
    (hostUnitB : ∀ k j, passageBlock B k j *ᵥ η = if k = j then η else 0)
    (probeUnitA : ∀ k, ∑ i, passageBlock A k i = 1)
    (probeUnitB : ∀ k, ∑ j, passageBlock B k j = 1)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R hostWord pins embed (normalizedGramChannel U mass))
    (saturation : normalizedGramChannel U mass * C.expectation = normalizedGramChannel U mass)
    (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) (jIso : Jᴴ*J = 1)
    (E : MarkedRectangularOperator R probe probe (fun _ => 0) (fun _ => 0))
    (L : MarkedRectangularOperator R (Fin.append probe hostWord) (Fin.append hostWord probe)
      (fun _ => 0) (fun _ => 0))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (e s : P.field.K) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readL : L.table.map embed = embed s • (orderedProductChart K J *
      (mixedProbePassage A B).map (starRingEnd ℂ) * (orderedProductChart J K)ᴴ)) :
    let W := mixedProbePassage A B
    Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧
      (W *ᵥ ·) '' (probeCurrent (D := D) (krausColumnSpan U) : Set (D×(I×I) → ℂ)) =
        {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan U} := by
  have sourceMate := source.mate mirror conjugate compatible edge left right
  have rank := C.saturatedKrausRank_eq_blockCount complete finite U positive source sourceMate saturation
  obtain ⟨twirl,twirlMate⟩ := NativeAnchoredChannel.mixed_probe_channel colour embed complete A B aIso aCoiso bIso bCoiso
    aHerm hostUnitA hostUnitB U positive source J jIso E L mirror conjugate compatible edge left right e s
    eLive sLive readE readL
  exact C.native_saturated_probe_cable complete ‹Nonempty I› finite A B aIso aCoiso bIso bCoiso probeUnitA probeUnitB
    U rank positive twirl twirlMate

end SymPlGH.TwoSorted.NativeUniformCodeModel
