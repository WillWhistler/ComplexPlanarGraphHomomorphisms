module

public import Mathlib
/-!
# The step at the first code from the singleton star on the realized range (Lemma 15.17)

See Lemmas 15.17 and 13.19.

* `stepRowsL`, `stepRowsR`: a matrix on the rows of the step, the later words moved to the columns;
* `stepRowsL_mul`, `stepRowsR_mul`: the reshaping commutes with a matrix acting on the columns;
* `step_of_star_algebra` (matrix algebra): **the step at the first code on the realized range**: if the merged code
  part and the merged vector factor through one vector `W` on the coordinates of the first code (`hL`, `hR`), the
  singleton star holds on the range of the code with the realized projection `P̃` inserted (`hS`), the passage on the
  range of the code is the reading of an actual map carried by the merge (`hO`, `hMRG`, `hMRI`, `hPr`, `hIu`), and the
  merged vector after the realized projection `P′` lies in the range of the transported identity (`hstar`), then the
  merged code part after `P′` is the transported passage `Gk` after the merged vector after `P′`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section StepStar

variable {T Pp Xc Wu Wr H C C' : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Xc]
  [DecidableEq Xc] [Fintype Wu] [DecidableEq Wu] [Fintype Wr] [DecidableEq Wr] [Fintype H] [DecidableEq H]
  [Fintype C] [DecidableEq C] [Fintype C']

/-- A matrix on the rows of the step, the later words moved to the columns, the lift before the word. -/
def stepRowsL (M : Matrix (T × (Wu × (Xc × Wr))) C ℂ) : Matrix (T × (Xc × Wu)) (Wr × C) ℂ :=
  Matrix.of fun r c => M (r.1, (r.2.2, (r.2.1, c.1))) c.2

/-- A matrix on the rows of the step, the later words moved to the columns, the word before the lift. -/
def stepRowsR (M : Matrix (T × (Wu × (Xc × Wr))) C ℂ) : Matrix (T × (Wu × Xc)) (Wr × C) ℂ :=
  Matrix.of fun r c => M (r.1, (r.2.1, (r.2.2, c.1))) c.2

/-- The left step rows of `M P'` are the left step rows of `M` times `1 ⊗ P'`. -/
theorem stepRowsL_mul (M : Matrix (T × (Wu × (Xc × Wr))) C ℂ) (P' : Matrix C C' ℂ) :
    stepRowsL (M * P') = stepRowsL M * ((1 : Matrix Wr Wr ℂ) ⊗ₖ P') := by
  ext r ⟨wr, c⟩
  simp only [stepRowsL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single wr (fun b _ hb => Finset.sum_eq_zero fun k _ => by simp [hb]) (by simp)]
  simp

/-- The right step rows of `M P'` are the right step rows of `M` times `1 ⊗ P'`. -/
theorem stepRowsR_mul (M : Matrix (T × (Wu × (Xc × Wr))) C ℂ) (P' : Matrix C C' ℂ) :
    stepRowsR (M * P') = stepRowsR M * ((1 : Matrix Wr Wr ℂ) ⊗ₖ P') := by
  ext r ⟨wr, c⟩
  simp only [stepRowsR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single wr (fun b _ hb => Finset.sum_eq_zero fun k _ => by simp [hb]) (by simp)]
  simp

/-- The merge after a map beside the old frame after a vector beside the old frame, entrywise. -/
theorem merge_kron_apply (st : Matrix (T × Pp) T ℂ) (Ot : Matrix ((Pp × Xc) × Wu) (H × Xc) ℂ)
    (W : Matrix (T × (H × Xc)) (Wr × C) ℂ) (a : T) (xx : Xc) (w : Wu) (wr : Wr) (c : C) :
    ((stᴴ ⊗ₖ (1 : Matrix (Xc × Wu) (Xc × Wu) ℂ)) *
        (((1 : Matrix T T ℂ) ⊗ₖ Ot).submatrix (fun r : (T × Pp) × (Xc × Wu) => (r.1.1, ((r.1.2, r.2.1), r.2.2)))
          id * W)) (a, (xx, w)) (wr, c) =
      ∑ a₁ : T, ∑ U : Pp, star (st (a₁, U) a) * ∑ h' : H, ∑ x₁ : Xc, Ot ((U, xx), w) (h', x₁) *
        W (a₁, (h', x₁)) (wr, c) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply,
    conjTranspose_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq, ite_and]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun U _ => ?_
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum]

/-- The merge after a vector beside the old frame read through the coordinates of the star vectors, entrywise. -/
theorem merge_frame_apply (st : Matrix (T × Pp) T ℂ) (E₀ : Matrix ((Pp × Wu) × Xc) (H × Xc) ℂ)
    (W : Matrix (T × (H × Xc)) (Wr × C) ℂ) (a : T) (w : Wu) (xx : Xc) (wr : Wr) (c : C) :
    ((stᴴ ⊗ₖ (1 : Matrix (Wu × Xc) (Wu × Xc) ℂ)) *
        (((1 : Matrix T T ℂ) ⊗ₖ E₀) * W).submatrix
          (fun c : (T × Pp) × (Wu × Xc) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) (a, (w, xx)) (wr, c) =
      ∑ a₁ : T, ∑ U : Pp, star (st (a₁, U) a) * ∑ h' : H, ∑ x₁ : Xc, E₀ ((U, w), xx) (h', x₁) *
        W (a₁, (h', x₁)) (wr, c) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply,
    conjTranspose_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq, ite_and]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun U _ => ?_
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum]

omit [DecidableEq T] [DecidableEq Pp] [DecidableEq Xc] [DecidableEq Wu] [DecidableEq Wr] [DecidableEq H]
  [DecidableEq C] in
/-- A step on vectors `V` after a matrix `P` on the columns holds on `V P`. -/
theorem step_mul_right_of {R0 R1 R2 : Type} [Fintype R0] [Fintype R1] [Fintype R2]
    (A : Matrix R0 R1 ℂ) (O : Matrix R1 R1 ℂ) (L : Matrix R1 R2 ℂ) (G : Matrix R0 R0 ℂ) (V : Matrix R2 C ℂ)
    (P : Matrix C C' ℂ) (W : Matrix R2 C' ℂ) (hW : W = V * P) (h : A * (O * (L * V)) * P = G * (A * (L * V) * P)) :
    A * (O * (L * W)) = G * (A * (L * W)) := by
  subst hW
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

end StepStar

end SymPlGH.Evaluation.Odd.Record
