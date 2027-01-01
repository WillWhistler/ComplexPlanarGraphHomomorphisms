module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvPinBlockTrace
public import SymPlGH.Evaluation.Odd.Structure.ChargedRefBlocks
public import SymPlGH.Evaluation.Odd.Structure.FineHostCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pin blocks of the cell are the transposed class-pair units

The class-pair unit is `z_c = z^L_I z^R_J`; the blocks of the charged passages out of the copied points are
class projections; and the fine host fills the class-pair corners.

At the matrices `M` of the left shore of a support pair, with the S-form chart `C` (right) and the T-form chart `D`
(left):

* `ShoreMatrices.L1_leftBlock_ref`: the block of `O_L` on the wire `V` out of `l` into the copied point is the left
  outer corner `z^L_l`;
* `ShoreMatrices.exists_L1_rightBlock_ref`: through a permutation `σ` of the right classes, the block of `O_R` on `V`
  out of `r` into the copied point is the right outer corner `z^R_(σ r)`;
* `ShoreMatrices.exists_Lv_pinBlock_eq`: **the product of the blocks of the two codes on the dual wire out of the
  copied point pair is the transposed class-pair unit** `(z_(l, σ r))ᵀ`;
* `RNatCell.exists_cellWvPinBlock_eq`: at the cell, `Q_(l, r) = B_(t₀ ← (l, r)) = (z_(l, σ r))ᵀ` for the blocks of
  the passage of the pins through `Wᵛ`; hence (`cellWvPinBlock_transpose_comm`, `cellWvPinBlock_transpose_onto`)
  the transposed pin blocks commute with the fine host `classPairCorners C D` and the fine host is onto each of
  their corners, and every transposed pin block is one class-pair unit (`exists_cellWvPinBlock_transpose_eq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The block of `O_L` on `V` from a class into the copied point is the left outer corner** `z^L_l`. -/
theorem L1_leftBlock_ref (l : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    passageBlock (M.L1.pass false) l charts.left.referenceClass = fineLeftOuter charts.right charts.left l := by
  have hC := (pair.classRefinement M.hadamard charts).2.2.1
  rw [M.L1_leftBlock, charts.left.passageBlock_chargedPassage_ref_into charts.leftForm M.hadamard.transpose l,
    Matrix.diagonal_transpose]
  ext x z
  rw [fineLeftOuter_apply hC, Matrix.diagonal_apply]
  by_cases h : x = z
  · subst h; simp
  · simp [h]

/-- The transported class projection of the S-form is the right outer corner. -/
theorem transport_classDiag_eq_fineRightOuter
    (hD : ∀ a b, (charts.left.row a).2 = (charts.left.row b).2 → (charts.right.column a).1 = (charts.right.column b).1)
    (J : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *
        Matrix.diagonal (fun x => if (charts.right.column x).1 = J then (1 : ℂ) else 0) *
        (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᴴ =
      fineRightOuter charts.right charts.left J := by
  ext x z
  rw [fineRightOuter_apply hD, MaskedDoubleHadamardForm.normalizedSource, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    hadamardClassScale_adjoint, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← hadamardClassScale_mul_self]; ring
  · ring

/-- **The block of `O_R` on `V` from a class into the copied point is a right outer corner**, through a permutation
of the right classes. -/
theorem exists_L1_rightBlock_ref :
    ∃ σ : Equiv.Perm (Fin (Fintype.card (Fin q) / pair.rightSupport.card)),
      ∀ r : Fin (Fintype.card (Fin q) / pair.rightSupport.card),
        passageBlock (M.L1.pass true) r charts.right.referenceClass =
        fineRightOuter charts.right charts.left (σ r) := by
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨σ, hσ⟩ := charts.right.exists_perm_passageBlock_ref_out charts.rightForm M.hadamard
    (fun k _ _ h => entR.pointBlock_offDiag k h)
  have hD := (pair.classRefinement M.hadamard charts).2.2.2.1
  refine ⟨σ, fun r => ?_⟩
  erw [M.L1_rightBlock]
  rw [hσ r, transport_classDiag_eq_fineRightOuter hD]

/-- **The pin block of the dual wire out of the copied point pair is a transposed class-pair unit**:
`B^(Vᵛ)_(p_L ← l) B^(Vᵛ)_(p_R ← r) = (z_(l, σ r))ᵀ`. -/
theorem exists_Lv_pinBlock_eq :
    ∃ σ : Equiv.Perm (Fin (Fintype.card (Fin q) / pair.rightSupport.card)),
      ∀ (l : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (r : Fin (Fintype.card (Fin q) /
        pair.rightSupport.card)), passageBlock (M.Lv.pass false) charts.left.referenceClass l *
          passageBlock (M.Lv.pass true) charts.right.referenceClass r =
        (fineClassPair charts.right charts.left (l, σ r))ᵀ := by
  obtain ⟨σ, hσ⟩ := M.exists_L1_rightBlock_ref
  have hC := (pair.classRefinement M.hadamard charts).2.2.1
  have hD := (pair.classRefinement M.hadamard charts).2.2.2.1
  refine ⟨σ, fun l r => ?_⟩
  have hLt : (fineLeftOuter charts.right charts.left l)ᵀ = fineLeftOuter charts.right charts.left l := by
    ext x z
    rw [Matrix.transpose_apply, fineLeftOuter_apply hC, fineLeftOuter_apply hC]
    by_cases h : x = z
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hcomm := fineLeftOuter_comm_rightOuter charts.right charts.left hD charts.rightForm l (σ r)
  erw [M.Lv_mate false, M.Lv_mate true, M.L1_leftBlock_ref, hσ r]
  rw [fineClassPair, Matrix.transpose_mul, hLt]
  have e := congrArg Matrix.transpose hcomm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hLt] at e
  exact e.symm

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The pin blocks of the cell are the transposed class-pair units**: through a permutation `σ` of the right
classes, `Q_(l, r) = B_(t₀ ← (l, r)) = (z_(l, σ r))ᵀ` for the passage of the pins through `Wᵛ`. -/
theorem exists_cellWvPinBlock_eq :
    ∃ σ : Equiv.Perm (S.outer.X true), ∀ l r,
      cellWvPinBlock Y (cellPairPt S) (l, r) = (fineClassPair S.charts.right S.charts.left (l, σ r))ᵀ := by
  obtain ⟨σ, hσ⟩ := Y.M.exists_Lv_pinBlock_eq
  refine ⟨σ, fun l r => ?_⟩
  rw [cellWvPinBlock_eq_Lv]
  erw [passageBlock_successiveCablePassage]
  exact hσ l r

end RNatCell

end SymPlGH.Evaluation.Odd.Record
