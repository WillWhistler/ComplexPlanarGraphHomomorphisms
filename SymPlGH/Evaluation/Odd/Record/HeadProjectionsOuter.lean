module

public import SymPlGH.Evaluation.Odd.Record.HeadSupportIdem
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable

/-!
# The head projections of the two outer codes (Lemmas 15.17 and 13.19)

Lemma 15.17 (the reference points cross every code literally), Lemmas 15.17 and 13.19.

In the extended family the two outer codes are COPY codes crossing by the literal exchange. So at any two head slots
the right multiplications by their point images commute, and likewise the left multiplications
(`FrobNewCodes.headCross_rightMulM`, `FrobNewCodes.headCross_leftMulM`); the head projections
`O_(p, p') = R(γ(p)) R(γ(p'))` are orthogonal idempotents summing to `1`, on the right and on the left
(`FrobNewCodes.headProjR_orth_outer`, `FrobNewCodes.headProjL_orth_outer`, `FrobNewCodes.headProjR_sum_outer`,
`FrobNewCodes.headProjL_sum_outer`): the head inputs of `ResolvedChargedData.openedSuppW₃_blockMask_of_comm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k)

/-- **The right multiplications by the point images of the two outer codes commute.** -/
theorem headCross_rightMulM (iL : Fin (Fintype.card (Cd.X (Sum.inl false))))
    (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) (p : (N.family.code (Sum.inl false)).H)
    (p' : (N.family.code (Sum.inl true)).H) :
    rightMulM R.toSlotFrame.mul (R.copyImage (Sum.inl true) iR p') *
        rightMulM R.toSlotFrame.mul (R.copyImage (Sum.inl false) iL p) =
      rightMulM R.toSlotFrame.mul (R.copyImage (Sum.inl false) iL p) *
        rightMulM R.toSlotFrame.mul (R.copyImage (Sum.inl true) iR p') :=
  (R.rightMulM_copyImage_comm_of_literal (s := Sum.inl false) (t := Sum.inl true)
    (fun g h h' => N.family_T_outer h h' g) iL iR p p').symm

/-- **The left multiplications by the point images of the two outer codes commute.** -/
theorem headCross_leftMulM (iL : Fin (Fintype.card (Cd.X (Sum.inl false))))
    (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) (p : (N.family.code (Sum.inl false)).H)
    (p' : (N.family.code (Sum.inl true)).H) :
    leftMulM R.toSlotFrame.mul (R.copyImage (Sum.inl true) iR p') *
        leftMulM R.toSlotFrame.mul (R.copyImage (Sum.inl false) iL p) =
      leftMulM R.toSlotFrame.mul (R.copyImage (Sum.inl false) iL p) *
        leftMulM R.toSlotFrame.mul (R.copyImage (Sum.inl true) iR p') := by
  rw [← leftMulM_vecProd_of R.toSlotFrame.mul_assoc, ← leftMulM_vecProd_of R.toSlotFrame.mul_assoc,
    vecProd_copyImage_comm R iL iR (N.family_T_outer p p')]

end FrobNewCodes

end SymPlGH.Evaluation.Odd.Record
