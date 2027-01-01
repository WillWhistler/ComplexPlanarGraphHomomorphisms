module

public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Core.Matrix.MatrixCablePassage


/-!
# The old frame cancels from a passage moved past a word by the frame with pairs (Lemmas 15.17 and 13.19)

Lemmas 15.17 and 13.19 (the passage through a word is the successive passage through
its letters).

* `frameCancel_sum4`, `frameCancel_sum`: rearrangements of finite sums;
* `ltensorMat_frame_cancel`: **moving `1_T ⊗ O` past a word `Wt` by the successive passage of `Wt` through the old
  frame `T` and the pairs is moving `O` past `Wt` by the passage of the pairs alone, beside `T`** (`Πᴴ Π = 1`); at the
  tail of the cut it turns `ltensorMat (adjoinedPass n) (1_T ⊗ Ô_ts)` into the passage relative to the later pairs
  conjugated by the passage of the pairs through the cell word of the first code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open scoped Kronecker

section FrameCancel

variable {T Zr Wt Y Y' : Type} [Fintype T] [DecidableEq T] [Fintype Zr] [DecidableEq Zr] [Fintype Wt]
  [DecidableEq Wt] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- A rearrangement of finite sums: the sums over the moved word and the old frame gathered first. -/
theorem frameCancel_sum {Wq Tq Iq Zq : Type} [Fintype Wq] [Fintype Tq] [Fintype Iq] [Fintype Zq]
    (A B : Wq → Tq → Iq → ℂ) (G : Zq → Zq → ℂ) (S S' : Iq → Zq → ℂ) :
    ∑ w : Wq, ∑ b : Tq, ∑ y : Zq, ∑ y' : Zq, star (∑ i : Iq, A w b i * S i y) * G y y' *
        (∑ j : Iq, B w b j * S' j y') =
      ∑ i : Iq, ∑ j : Iq, (∑ w : Wq, ∑ b : Tq, star (A w b i) * B w b j) *
        (∑ y : Zq, ∑ y' : Zq, star (S i y) * G y y' * S' j y') := by
  have h : ∀ w b y y', star (∑ i : Iq, A w b i * S i y) * G y y' * (∑ j : Iq, B w b j * S' j y') =
      ∑ i : Iq, ∑ j : Iq, (star (A w b i) * B w b j) * (star (S i y) * G y y' * S' j y') := by
    intro w b y y'
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (i : Iq) _ => Finset.sum_congr rfl fun (j : Iq) _ => ?_
    ring
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  have e1 : ∀ F : Wq → Tq → Zq → Zq → Iq → Iq → ℂ, ∑ w : Wq, ∑ b : Tq, ∑ y : Zq, ∑ y' : Zq, ∑ i : Iq, ∑ j : Iq,
      F w b y y' i j = ∑ q : Wq × Tq × Zq × Zq × Iq × Iq, F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
    intro F; simp only [Fintype.sum_prod_type]
  have e2 : ∀ F : Wq → Tq → Zq → Zq → Iq → Iq → ℂ, ∑ i : Iq, ∑ j : Iq, ∑ y : Zq, ∑ y' : Zq, ∑ w : Wq, ∑ b : Tq,
      F w b y y' i j = ∑ q : Iq × Iq × Zq × Zq × Wq × Tq, F q.2.2.2.2.1 q.2.2.2.2.2 q.2.2.1 q.2.2.2.1 q.1 q.2.1 := by
    intro F; simp only [Fintype.sum_prod_type]
  rw [e1 (fun w b y y' i j => star (A w b i) * B w b j * (star (S i y) * G y y' * S' j y')),
    e2 (fun w b y y' i j => star (A w b i) * B w b j * (star (S i y) * G y y' * S' j y'))]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.2.2.2.1, q.1, q.2.1)
      invFun := fun q => (q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.2.2.2.1, q.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

/-- **The old frame cancels from a passage moved past a word by the frame with pairs** (matrix algebra): moving
`1_T ⊗ O` past `Wt` by the successive passage of `Wt` through the old frame `T` and then the pairs is moving `O`
past `Wt` by the passage of the pairs alone, beside `T` (`Πᴴ Π = 1`). -/
theorem ltensorMat_frame_cancel (Pw : Matrix (Wt × T) (T × Wt) ℂ) (hPw : Pwᴴ * Pw = 1)
    (Sp : Matrix (Wt × Zr) (Zr × Wt) ℂ) (O : Matrix (Zr × Y') (Zr × Y) ℂ) :
    ltensorMat (successiveCablePassage Pw Sp) (((1 : Matrix T T ℂ) ⊗ₖ O).submatrix
        (Equiv.prodAssoc T Zr Y') (Equiv.prodAssoc T Zr Y)) =
      ((1 : Matrix T T ℂ) ⊗ₖ ltensorMat Sp O).submatrix (Equiv.prodAssoc T Zr (Wt × Y'))
        (Equiv.prodAssoc T Zr (Wt × Y)) := by
  have hP : ∀ a i a' j, ∑ w : Wt, ∑ b : T, star (Pw (w, b) (a, i)) * Pw (w, b) (a', j) =
      if a = a' ∧ i = j then 1 else 0 := by
    intro a i a' j
    have e := congrFun (congrFun hPw (a, i)) (a', j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    exact e
  ext ⟨⟨a, z⟩, u, y⟩ ⟨⟨a', z'⟩, u', y'⟩
  simp only [ltensorMat, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, passInMat, Matrix.of_apply,
    kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    star_one, star_zero, apply_ite star, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e := frameCancel_sum (fun w b i => Pw (w, b) (a, i)) (fun w b j => Pw (w, b) (a', j))
    (fun y1 y2 => O (y1, y) (y2, y')) (fun i y1 => Sp (i, y1) (z, u)) (fun j y2 => Sp (j, y2) (z', u'))
  calc _ = ∑ w : Wt, ∑ b : T, ∑ y1 : Zr, ∑ y2 : Zr, star (∑ i : Wt, Pw (w, b) (a, i) * Sp (i, y1) (z, u)) *
        O (y1, y) (y2, y') * (∑ j : Wt, Pw (w, b) (a', j) * Sp (j, y2) (z', u')) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := e
    _ = _ := by
        simp only [hP, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
        split_ifs
        · simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
        · rfl

end FrameCancel

end SymPlGH.Evaluation.Odd.Record
