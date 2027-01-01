module

public import SymPlGH.Paper.Section14StepsDisplacementWiresStep4

@[expose] public section

attribute [local simp] Function.swap

/-!
# The displacement wires of Step 4 of the right side (Section 14.6, Lemma 14.17 (f))

The mirror of `isMatrixChannel_kapFamilyW_of_sop`: the left colour passes the matrices of the right colour wire by
the adjoints of the crossings, whose blocks are those of `Cᵀ`.

* `isMatrixChannel_kapFamilyW_of_sop_right` (**Lemma 14.17 (f)**, right side): for the wire of a channel on the
  matrices of the right colour wire, the family `n^{-1/2} κ_{x̂x}(W E_g)` formed with `Cᵀ` is a channel on the
  matrices.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsDisplacementWires

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsWeightWireKap SymPlGH.Paper.StepsMatricesRoute
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D

variable {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
  (had : (blockMatrix D).IsHadamard)

include periodPositive torsion had in
/-- **Lemma 14.17 (f), the channel `Ψ`, for a wire of the right side read off a channel on the matrices**: if the
map of the family `W E_g` is realisable on the matrices of the right colour wire, then `n^{-1/2} κ_{x̂x}(W E_g)`
formed with `Cᵀ` is a channel on the matrices: the left colour, cupped between the two legs of the matrices,
passes back through them by the adjoint of the crossing of `C^{∘u'}`, the map of `W E_g` is applied, it passes
forward by the adjoint of the crossing of `C^{∘u}` and is capped. -/
theorem isMatrixChannel_kapFamilyW_of_sop_right (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod) (hu' : u'.natAbs.Coprime phasePeriod)
    (hU : (StepsRuns.pw Cᵀ u).IsHadamard) (hU' : (StepsRuns.pw Cᵀ u').IsHadamard) {r d : ℕ} [NeZero r]
    {A : StepsDisplacement.SideAlgebra (Fin q) r d} (M : StepsDisplacement.DisplacementWire A)
    (hS : RealisableOnMatrices (controlWire D rc) (StepsChannel.sop (fun g => M.W * A.E g))) :
    IsMatrixChannel D (controlWire D rc) (StepsOtherPassageChannel.kapFamilyW M Cᵀ u u') := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hT : StepsChannel.sop (fun g => M.W * A.E g) ≠ 0 := by
    intro h0
    have e := StepsChannel.sop_mulVec (fun g => M.W * A.E g) 1
    rw [h0, Matrix.zero_mulVec] at e
    have e1 : StepsChannel.kraus (fun g => M.W * A.E g) 1 = 1 := by
      have := StepsOtherPassageChannel.WE_sum_adj M
      simpa [StepsChannel.kraus] using this
    rw [e1] at e
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin q))
    have := congrFun e (x, x)
    simp [StepsChannel.vecE] at this
  obtain ⟨p0, x0, hne⟩ := exists_nonzero_reading (matricesChart_iso (controlWire D rc))
    (matricesChart_iso (controlWire D rc)) hT
  have hS0 := rescale_current hS p0 x0 hne
  set k := ((controlWire D rc).matricesChart * StepsChannel.sop (fun g => M.W * A.E g) *
    (controlWire D rc).matricesChartᴴ) p0 x0
  have hSC : RealisableC (prodC (controlWire D rc).toCharged (controlWire D rc).toCharged.dual)
      (prodC (controlWire D rc).toCharged (controlWire D rc).toCharged.dual)
      (k⁻¹ • StepsChannel.sop (fun g => M.W * A.E g)) := by
    unfold RealisableC
    have z := matrices_cur_zero D (controlWire D rc)
    change _ ∈ D.residuePalette.currentCodeMapBank _ _ (controlWire D rc).toCharged.matrices.cur
      (controlWire D rc).toCharged.matrices.cur _ _
    rw [z]
    exact hS0
  have z2 : Fin.append ((controlWire D rc).toCharged.cur) ((controlWire D lc).toCharged.cur) = 0 := appendZero
  have z2' : Fin.append ((controlWire D lc).toCharged.cur) ((controlWire D rc).toCharged.cur) = 0 := appendZero
  have c1 : RealisablePassageC (controlWire D lc).toCharged (controlWire D rc).toCharged
      (crossing C u')ᴴ := by
    unfold RealisablePassageC
    rw [z2, z2']
    exact D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate lc.compatible
      (crossing_currentBank D positive lc periodPositive phasePositive dvd leftDivides rightDivides torsion
        phaseTorsion had hu')
  have c2 : RealisablePassageC (controlWire D lc).toCharged (controlWire D rc).toCharged
      (crossing C u)ᴴ := by
    unfold RealisablePassageC
    rw [z2, z2']
    exact D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate lc.compatible
      (crossing_currentBank D positive lc periodPositive phasePositive dvd leftDivides rightDivides torsion
        phaseTorsion had hu)
  have T := matrices_passage_bankC lc _ _ c1 c2 hSC
  rw [route_eq_sop _ _ _ _ ((StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹) (by
    have h := StepsOtherPassageChannel.sqd_ne_zero' (Fintype.card_ne_zero (α := Fin q))
    exact mul_ne_zero (inv_ne_zero h) (star_ne_zero.mpr (inv_ne_zero h)))] at T
  unfold RealisableC at T
  have z := matrices_cur_zero D (controlWire D rc)
  change _ ∈ D.residuePalette.currentCodeMapBank _ _ (controlWire D rc).toCharged.matrices.cur
      (controlWire D rc).toCharged.matrices.cur _ _ at T
  rw [z] at T
  have Tn := neutralBank_of_currentBank T
  have hb2 : ∀ y y', passageBlock (crossing C u)ᴴ y y' = StepsOtherColour.Pp Cᵀ u u y' y :=
    StepsOtherPassageRealisable.passageBlock_crossing_adj _ u
  have hb1 : ∀ yh y', (passageBlock (crossing C u')ᴴ yh y')ᴴ = StepsOtherColour.Pp Cᵀ u' u' y' yh :=
    fun yh y' => by
      rw [StepsOtherPassageRealisable.passageBlock_crossing_adj, StepsBaseVector.Pp_herm]
  have hfam : (fun p : Fin q × Fin q × Fin r => (StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹ •
      ∑ m, passageBlock (crossing C u)ᴴ p.2.1 m * (M.W * A.E p.2.2) * (passageBlock (crossing C u')ᴴ p.1 m)ᴴ) =
      StepsOtherPassageChannel.kapFamilyW M Cᵀ u u' := by
    funext p
    simp only [hb1, hb2, StepsOtherPassageChannel.kapFamilyW, StepsOtherColour.kap]
  rw [hfam] at Tn
  have hk : k⁻¹ * ((StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹ *
      star (StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹)⁻¹ ≠ 0 := by
    have h := StepsOtherPassageChannel.sqd_ne_zero' (Fintype.card_ne_zero (α := Fin q))
    exact mul_ne_zero (inv_ne_zero hne) (inv_ne_zero (mul_ne_zero (inv_ne_zero h) (star_ne_zero.mpr (inv_ne_zero h))))
  have Tn' := D.neutralCodeMapBank_smul Tn _ (inv_ne_zero hk)
  rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at Tn'
  exact ⟨Tn', StepsOtherPassageChannel.kapFamilyW_unital M hU hU', StepsOtherPassageChannel.kapFamilyW_tp M hU hU',
    StepsOtherPassageChannel.kapFamilyW_ones M hU hU'⟩

end SymPlGH.Paper.StepsDisplacementWires
