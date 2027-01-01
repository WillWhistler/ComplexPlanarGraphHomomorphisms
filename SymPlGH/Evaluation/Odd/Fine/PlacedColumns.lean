module

public import SymPlGH.Evaluation.Odd.Fine.FrameRightUnits
public import SymPlGH.Evaluation.Odd.Fine.BankCompression
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots
public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition

/-!
# Columns of placed states opened by the slots before the last two ((Lemma 15.17); (b), (d))

Lemma 15.17, (b) (the bundle product), (d) (the bundle over the position pairs).

A column of states of the last two slots indexed by the coordinates of a word (`r : W → state`) gives the frame matrix
of the right multiplications by the placed states (`placedColumn`), opened by the slots before the last two with the
matrix of the right multiplications on the last two slots (`placedPairColumn`, `pairOpened_placedColumn`), commuting
with the
regular projection (`regular_placedColumn`); its compression is the column of the right multiplications of the
reference by the compressed placed states (`cmp_placedColumn`).

* `cellTup_eq_lastPart`: the two readings of the points of the last two slots agree;
* `PairOpened.add`, `PairOpened.zero`, `PairOpened.sum`: the opened matrices are closed under sums;
* `PairOpened.eq_of_same`: an opened matrix is determined by the matrix of the last two slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The two readings of the points of the last two slots agree.** -/
theorem cellTup_eq_lastPart : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (τ : F.Tup sort),
    cellTup F sort τ = lastPart sort τ
  | 0, _, _ => rfl
  | _ + 1, sort, τ => cellTup_eq_lastPart (slotTail sort) (Fin.tail τ)

/-- Opening at the last pair is additive. -/
theorem PairOpened.add {n : ℕ} {sort : Fin (n + 2) → σ} {M M' : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f f' : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ} (h : PairOpened sort M f)
    (h' : PairOpened sort M' f') : PairOpened sort (M + M') (f + f') := by
  have e := h.sub (h'.smul (-1))
  simpa only [neg_one_smul, sub_neg_eq_add] using e

/-- Zero is opened at the last pair by zero. -/
theorem PairOpened.zero {n : ℕ} (sort : Fin (n + 2) → σ) :
    PairOpened sort (0 : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) 0 := by
  have h := pairOpened_one_kron (F := F) (0 : Matrix Yb Ya ℂ) sort
  simpa only [Matrix.kronecker_zero] using h

/-- Opening at the last pair is preserved by finite sums. -/
theorem PairOpened.sum {n : ℕ} {sort : Fin (n + 2) → σ} {ι : Type} (s : Finset ι)
    {M : ι → Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : ι → Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ}
    (h : ∀ i ∈ s, PairOpened sort (M i) (f i)) : PairOpened sort (∑ i ∈ s, M i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PairOpened.zero (F := F) (Ya := Ya) (Yb := Yb) sort
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section Placed

variable {n : ℕ} (sort : Fin (n + 2) → σ) {W : Type} [Fintype W] [DecidableEq W]

/-- **The frame matrix of a column of placed states**: at the coordinate `z` of the word, the right multiplication of
the frame by the state `r z` of the last two slots placed on the frame. -/
def placedColumn (r : W → Matrix (F.Tup (lastTwo sort)) Unit ℂ) : Matrix (F.Tup sort × W) (F.Tup sort × Unit) ℂ :=
  ∑ z, ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Matrix.single z () (1 : ℂ)) *
    (frobeniusRightAction (F.frameMul sort) (placeLast sort (r z)) ⊗ₖ (1 : Matrix Unit Unit ℂ))

/-- The matrix of the last two slots of a column of placed states. -/
def placedPairColumn (r : W → Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    Matrix (F.Tup (lastTwo sort) × W) (F.Tup (lastTwo sort) × Unit) ℂ :=
  ∑ z, ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ Matrix.single z () (1 : ℂ)) *
    (frobeniusRightAction (F.frameMul (lastTwo sort)) (r z) ⊗ₖ (1 : Matrix Unit Unit ℂ))

/-- **A column of placed states is opened by the slots before the last two.** -/
theorem pairOpened_placedColumn (r : W → Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    PairOpened sort (placedColumn sort r) (placedPairColumn sort r) :=
  PairOpened.sum _ fun z _ => (pairOpened_frameRight sort (r z)).mul (pairOpened_one_kron _ sort)

variable {k : ℕ} (R : F.SlotResolution sort k)

/-- **A column of placed states commutes with the regular projection.** -/
theorem regular_placedColumn (r : W → Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    FrameBank.Regular (R := R) (placedColumn sort r) := by
  unfold FrameBank.Regular placedColumn
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [frameRight_regular R]

/-- **The compression of a column of placed states** is the column of the right multiplications of the reference by
the compressed placed states. -/
theorem cmp_placedColumn (r : W → Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    FrameBank.cmp (R := R) (placedColumn sort r) =
      ∑ z, frobRight (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort (r z)) ⊗ₖ Matrix.single z () (1 : ℂ) := by
  unfold FrameBank.cmp placedColumn
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [compress_frameRight R, frobRight_eq_rightAction]

end Placed

end SymPlGH.Evaluation.Odd.Fine
