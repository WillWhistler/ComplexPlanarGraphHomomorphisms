module

public import SymPlGH.Evaluation.Odd.Structure.OuterStepMerges
public import SymPlGH.Evaluation.Odd.Fine.OpenedRightTensor
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame

/-!
# The step merge carries the right action through the pair to right multiplication (Lemmas 15.17 and 13.19)

Section 15 (the old slot maps into the bundle by the relative unit, a unital algebra map; the
merges one pair at a time), Lemma 13.19 (opened points: the merges `β_i = m (I ⊗ γ_i)` intertwine both
actions; the right action of the reference on an opening is through the inverse passage).

For a code family `F` on two sorts with an outer opening `O`, `c_P` the compressed passage of the reference through the
pair carrier (the points of the two codes):

* `stepOne_adjoint_eq_mergeRows`: the adjoint of the step merge at `x` is the merge `m (1 ⊗ γ_(x₂))` of the point of
  sort `true` after the merge `m (1 ⊗ γ_(x₁))` of the point of sort `false`, beside the other point;
* `stepOne_adjoint_openedRight`: **the adjoint of the step merge at `x` carries the right action through the pair
  carrier to right multiplication**, `stepOne_xᴴ (openedRight c_P T) = R_(T η) stepOne_xᴴ`;
* `stepOne_adjoint_leftMul`: it is left linear, `stepOne_xᴴ (A ⊗ 1) = A stepOne_xᴴ` for `A` in the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The adjoint of the step merge as two merge rows**: the merge of the point of sort `true` at its slot after the
merge of the point of sort `false` at the other, beside the point of sort `true`. -/
theorem stepOne_adjoint_eq_mergeRows (x : PositionPair F O) :
    (stepOne F O x)ᴴ =
      F.compMulOf O.sort O.res.ι *
          ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ compSlotCols O.res true (pairSlots F O x).2) *
        ((F.compMulOf O.sort O.res.ι *
          ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ compSlotCols O.res false (pairSlots F O x).1)) ⊗ₖ
            (1 : Matrix (F.X true) (F.X true) ℂ)).submatrix id
          (Equiv.prodAssoc (Fin O.k) (F.X false) (F.X true)).symm := by
  have hcols : ∀ {A B C D : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B C ℂ) (g : D → C),
      M * N.submatrix id g = (M * N).submatrix id g := by
    intro A B C D _ M N g
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [stepOne_adjoint_eq_merges, hcols, Matrix.mul_assoc (F.compMulOf O.sort O.res.ι),
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The adjoint of the step merge carries the right action through the pair carrier to right multiplication**
(Section 15 and Lemma 13.19): each merge row carries the right action through the line of its code to
right multiplication (`compSlotCols_pass`), and the merge of the first point carries it beside the second
(`kron_openedRight_successive`). -/
theorem stepOne_adjoint_openedRight (x : PositionPair F O) (T : Matrix (Fin O.k) (Fin O.k) ℂ) :
    (stepOne F O x)ᴴ *
        openedRight (F.compMulOf O.sort O.res.ι) O.res.unitCol
          (F.compPass (FrameChain.pairCarrier F) O.sort O.res.ι) T =
      frobRight (F.compMulOf O.sort O.res.ι) (T * O.res.unitCol) * (stepOne F O x)ᴴ := by
  have hP : F.compPass (FrameChain.pairCarrier F) O.sort O.res.ι =
      successiveCarrierPassage (F.compPass (F.lineCarrier false) O.sort O.res.ι)
        (F.compPass (F.lineCarrier true) O.sort O.res.ι) :=
    CodeFamily.compPass_tensor O.res (codeCarrier F false) (codeCarrier F true)
  have uf := O.res.compPass_unitary' (F.lineCarrier false)
  have ut := O.res.compPass_unitary' (F.lineCarrier true)
  have hf := merge_openedRight_of_pass O.res.specialDaggerFrobenius
    (F.compPass (F.lineCarrier false) O.sort O.res.ι) uf.1 _ (compSlotCols_pass O.res false (pairSlots F O x).1)
  have ht := merge_openedRight_of_pass O.res.specialDaggerFrobenius
    (F.compPass (F.lineCarrier true) O.sort O.res.ι) ut.1 _ (compSlotCols_pass O.res true (pairSlots F O x).2)
  have hL : ∀ T, LeftLin (F.compMulOf O.sort O.res.ι)
      (openedRight (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass (F.lineCarrier true) O.sort O.res.ι) T) :=
    openedRight_leftLin O.res.specialDaggerFrobenius _ ut.1 ut.2 (O.res.compPass_mul' (F.lineCarrier true))
  rw [hP, stepOne_adjoint_eq_mergeRows, Matrix.mul_assoc,
    kron_openedRight_successive O.res.specialDaggerFrobenius _ _ _ hf hL, ← Matrix.mul_assoc, ht,
    Matrix.mul_assoc]

/-- **The adjoint of the step merge is left linear**: `stepOne_xᴴ (A ⊗ 1) = A stepOne_xᴴ` for `A` in the reference. -/
theorem stepOne_adjoint_leftMul (x : PositionPair F O) {A : Matrix (Fin O.k) (Fin O.k) ℂ} (hA : A ∈ O.res.refAlg) :
    (stepOne F O x)ᴴ * (A ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) =
      A * (stepOne F O x)ᴴ := by
  have hm : A * F.compMulOf O.sort O.res.ι =
      F.compMulOf O.sort O.res.ι * (A ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) := hA
  have row : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (γ : Matrix (Fin O.k) Y ℂ),
      F.compMulOf O.sort O.res.ι * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ γ) *
          (A ⊗ₖ (1 : Matrix Y Y ℂ)) =
        A * (F.compMulOf O.sort O.res.ι * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ γ)) := by
    intro Y _ _ γ
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show A ⊗ₖ γ = (A ⊗ₖ (1 : Matrix (Fin O.k) (Fin O.k) ℂ)) * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ γ) by
        rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, ← hm, Matrix.mul_assoc]
  rw [stepOne_adjoint_eq_mergeRows]
  set M₁ := F.compMulOf O.sort O.res.ι *
    ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ compSlotCols O.res false (pairSlots F O x).1)
  set M₂ := F.compMulOf O.sort O.res.ι *
    ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ compSlotCols O.res true (pairSlots F O x).2)
  have h₁ : (M₁ ⊗ₖ (1 : Matrix (F.X true) (F.X true) ℂ)).submatrix id
        (Equiv.prodAssoc (Fin O.k) (F.X false) (F.X true)).symm *
        (A ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) =
      (A ⊗ₖ (1 : Matrix (F.X true) (F.X true) ℂ)) * (M₁ ⊗ₖ (1 : Matrix (F.X true) (F.X true) ℂ)).submatrix id
        (Equiv.prodAssoc (Fin O.k) (F.X false) (F.X true)).symm := by
    have e : M₁ * (A ⊗ₖ (1 : Matrix (F.X false) (F.X false) ℂ)) = A * M₁ :=
      row (compSlotCols O.res false (pairSlots F O x).1)
    have e' : ∀ v t a, ∑ x, M₁ v (x, a) * A x t = ∑ x, A v x * M₁ x (t, a) := by
      intro v t a
      have h := congrFun (congrFun e v) (t, a)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      exact h
    ext ⟨v, y⟩ ⟨t, a, b⟩
    simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
    by_cases hy : y = b
    · simp only [hy, ite_true]
      exact e' v t a
    · simp only [hy, ite_false, Finset.sum_const_zero]
  first | rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, row, Matrix.mul_assoc] | (rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, row]; dsimp only; rw [Matrix.mul_assoc])

end SymPlGH.Evaluation.Odd.Codes
