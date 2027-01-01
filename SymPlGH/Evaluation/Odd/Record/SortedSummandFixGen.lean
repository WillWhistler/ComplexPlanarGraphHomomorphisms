module

public import SymPlGH.Evaluation.Odd.Record.SortedSummandFix

/-!
# The summand of the pairs of any lift is fixed by the merged projection (Section 15)

See Section 15.

The merged projection `1 ⊗ Dm` fixes the regular compression `(ι′ᴴ ⊗ 1) i` of the whole presentation
(`sorted_present_fix`), so the summands of the pairs of the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of any `G` are fixed by it,
whatever the part of `G` outside the regular range.

* `lift_eq`: the lift read through `α` is `(A ⊗ 1) G (A ⊗ 1)ᴴ`, `A = i` read through `α`;
* `compress_sorted_eq`: `(ι′_B ⊗ 1)ᴴ A = Z`, the regular compression read in the sorted coordinates;
* `conj_summand_plain`, `summand_fix_of_compress`: the summand of `(A ⊗ 1) G (A ⊗ 1)ᴴ` is `Pm G Pmᴴ`, and it is
  fixed on both sides by `1 ⊗ (Dm ⊗ 1)` when `1 ⊗ Dm` fixes `(ιᴴ ⊗ 1) A`;
* `merged_pin_fix_gen`: `merged_pin_fix` with `A` only compressed to `Z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

section Generic

variable {T Tb R Kk Bx Dx W H Y Kr A Pw CD : Type} [Fintype T] [DecidableEq T] [Fintype Tb] [DecidableEq Tb]
  [Fintype R] [DecidableEq R] [Fintype Kk] [DecidableEq Kk] [Fintype Bx] [DecidableEq Bx] [Fintype Dx]
  [DecidableEq Dx] [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype Y]
  [DecidableEq Y] [Fintype Kr] [DecidableEq Kr] [Fintype A] [DecidableEq A]
  [Fintype Pw] [DecidableEq Pw] [Fintype CD]

/-- **The lift read through `α`** is `(A ⊗ 1) G (A ⊗ 1)ᴴ`, `A = i` read through `α`. -/
theorem lift_eq {Tr : Type} [Fintype Tr] [DecidableEq Tr] (i : Matrix (T × W) H ℂ) (J : Matrix (H × Y) (H × Y) ℂ)
    (α : Tr ≃ T × W) :
    ((i ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ).submatrix (α.prodCongr (Equiv.refl Y))
        (α.prodCongr (Equiv.refl Y)) =
      (i.submatrix α id ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (i.submatrix α id ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  have hs : (i ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (α.prodCongr (Equiv.refl Y)) id =
      i.submatrix α id ⊗ₖ (1 : Matrix Y Y ℂ) := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp [Matrix.kroneckerMap_apply]
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, ← conjTranspose_submatrix, hs]

/-- **The regular compression in the sorted coordinates**: `(ι′_B ⊗ 1)ᴴ A = ((ι′ᴴ ⊗ 1) i)` read through `γ`, when
`ι′ = (ι′_B ⊗ 1)` read through `β`, `σ`. -/
theorem compress_sorted_eq (ι' : Matrix T R ℂ) (i : Matrix (T × W) H ℂ) (β : T ≃ Tb × Dx) (σ : R ≃ (Kk × Bx) × Dx)
    (ιB : Matrix Tb (Kk × Bx) ℂ) (hι : ι' = (ιB ⊗ₖ (1 : Matrix Dx Dx ℂ)).submatrix β σ) :
    (ιB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ *
        i.submatrix ((Equiv.prodAssoc _ _ _).symm.trans (β.symm.prodCongr (Equiv.refl W))) id =
      ((ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * i).submatrix
        ((Equiv.prodAssoc _ _ _).symm.trans (σ.symm.prodCongr (Equiv.refl W))) id := by
  set α := (Equiv.prodAssoc Tb Dx W).symm.trans (β.symm.prodCongr (Equiv.refl W)) with hα
  set γ := (Equiv.prodAssoc (Kk × Bx) Dx W).symm.trans (σ.symm.prodCongr (Equiv.refl W)) with hγ
  have hk : (ι' ⊗ₖ (1 : Matrix W W ℂ)).submatrix α γ = ιB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ) := by
    subst hι
    ext ⟨tb, d, w⟩ ⟨kb, d', w'⟩
    simp only [hα, hγ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.apply_symm_apply,
      Matrix.one_apply, Prod.mk.injEq, ite_and]
    by_cases hd : d = d' <;> by_cases hw : w = w' <;> simp [hd, hw]
  have hk' : (ι'ᴴ ⊗ₖ (1 : Matrix W W ℂ)).submatrix γ α = (ιB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ := by
    rw [← hk, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  rw [← hk', Matrix.submatrix_mul_equiv]

/-- **The summand of the pairs of a conjugate `(A ⊗ 1) G (A ⊗ 1)ᴴ`**, regrouped, is `Pm G Pmᴴ`. -/
theorem conj_summand_plain (ι : Matrix T R ℂ) (m : Matrix R Kk ℂ) (X0 : Matrix (T × A) Kr ℂ)
    (J : Matrix (Kr × Y) (Kr × Y) ℂ) :
    (((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
        (((ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((X0 ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (X0 ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) *
          ((ι ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (Equiv.prodAssoc Kk A Y).symm
        (Equiv.prodAssoc Kk A Y).symm =
      ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id) * J *
        ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ := by
  set P := (m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0 with hP
  have hPk : P ⊗ₖ (1 : Matrix Y Y ℂ) = ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
      ((ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (X0 ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [hP, conjTranspose_kronecker _ (1 : Matrix Y Y ℂ), conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have e : ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
        (((ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((X0 ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (X0 ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) *
          ((ι ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (P ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (P ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [hPk]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 4
    rw [conjTranspose_kronecker (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ (1 : Matrix Y Y ℂ), conjTranspose_conjTranspose,
      conjTranspose_one]
  rw [e, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, ← conjTranspose_submatrix]

/-- **`1 ⊗ (Dm ⊗ 1)` fixes `Pm`** when `1 ⊗ Dm` fixes `(ιᴴ ⊗ 1) A`. -/
theorem summand_factor_fix (ι : Matrix T R ℂ) (m : Matrix R Kk ℂ) (Dm : Matrix A A ℂ) (X0 : Matrix (T × A) Kr ℂ)
    (hZ : ((1 : Matrix R R ℂ) ⊗ₖ Dm) * ((ιᴴ ⊗ₖ (1 : Matrix A A ℂ)) * X0) = (ιᴴ ⊗ₖ (1 : Matrix A A ℂ)) * X0) :
    ((1 : Matrix Kk Kk ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id =
      (((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id := by
  have h1 : (1 : Matrix Kk Kk ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ)) =
      Fine.rtensorMat ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm) Y := by
    ext ⟨a, w, y⟩ ⟨b, w', y'⟩
    simp [Fine.rtensorMat, Matrix.kroneckerMap_apply, mul_assoc]
  have h2 : ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm) * ((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) =
      (m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0 := by
    have hc : ((1 : Matrix Kk Kk ℂ) ⊗ₖ Dm) * (m ⊗ₖ (1 : Matrix A A ℂ))ᴴ =
        (m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ Dm) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
    have hι : (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ = ιᴴ ⊗ₖ (1 : Matrix A A ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one]
    rw [hι, Matrix.mul_assoc _ _ X0, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hZ]
  rw [h1, ← rtensorMat_mul_kron, h2]

/-- **The summand of the pairs of `(A ⊗ 1) G (A ⊗ 1)ᴴ` is fixed by `1 ⊗ (Dm ⊗ 1)` on both sides** when `1 ⊗ Dm`
fixes `(ιᴴ ⊗ 1) A` and `Dm` is self-adjoint. -/
theorem summand_fix_of_compress (ι : Matrix T R ℂ) (m : Matrix R Kk ℂ) (Dm : Matrix A A ℂ) (hDs : Dmᴴ = Dm)
    (X0 : Matrix (T × A) Kr ℂ) (J : Matrix (Kr × Y) (Kr × Y) ℂ)
    (hZ : ((1 : Matrix R R ℂ) ⊗ₖ Dm) * ((ιᴴ ⊗ₖ (1 : Matrix A A ℂ)) * X0) = (ιᴴ ⊗ₖ (1 : Matrix A A ℂ)) * X0) :
    ((1 : Matrix Kk Kk ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id) * J *
        ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ) =
      ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id) * J *
        ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ ∧
      (((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id) * J *
        ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ) *
        ((1 : Matrix Kk Kk ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id) * J *
        ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ := by
  have hf := summand_factor_fix (Y := Y) ι m Dm X0 hZ
  have hs : ((1 : Matrix Kk Kk ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ =
      (1 : Matrix Kk Kk ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    simp only [conjTranspose_kronecker, conjTranspose_one, hDs]
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hf]
  · have hf' : ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ *
          ((1 : Matrix Kk Kk ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ))) =
        ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ := by
      conv_lhs => rw [← hs]
      rw [← conjTranspose_mul, hf]
    rw [Matrix.mul_assoc, hf']

/-- **`merged_pin_fix` with `A` only compressed to `Z`**: `(ι_B ⊗ 1)ᴴ A = Z` and `1 ⊗ Dm` fixes `Z`. -/
theorem merged_pin_fix_gen (Tm : Matrix (Kk × ((Pw × W) × Y)) (Kk × ((Pw × W) × Y)) ℂ) (ιB : Matrix Tb (Kk × Bx) ℂ)
    (mB : Matrix (Kk × Bx) Kk ℂ) (mD : CD → Matrix (Kk × Dx) Kk ℂ)
    (hD : ∑ d, mD d * (mD d)ᴴ = 1) (pin : Matrix Pw Dx ℂ) (Dm : Matrix (Dx × W) (Dx × W) ℂ)
    (Zs : Matrix ((Kk × Bx) × (Dx × W)) Kr ℂ) (As : Matrix (Tb × (Dx × W)) Kr ℂ)
    (hAs : (ιB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * As = Zs)
    (hDZ : ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ Dm) * Zs = Zs) (PJ : CD → Matrix (Kk × W) (Kk × W) ℂ)
    (hPJ : ∀ d, PJ d * ((mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        ((mB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Zs).submatrix (Equiv.prodAssoc Kk Dx W) id) =
      (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        ((mB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Zs).submatrix (Equiv.prodAssoc Kk Dx W) id)
    (hT : ∀ d, Tm * Fine.rtensorMat (((1 : Matrix Kk Kk ℂ) ⊗ₖ (pin ⊗ₖ (1 : Matrix W W ℂ))) *
        (mD d ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc Kk Dx W).symm id) Y =
      Fine.rtensorMat (((1 : Matrix Kk Kk ℂ) ⊗ₖ (pin ⊗ₖ (1 : Matrix W W ℂ))) *
        (mD d ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc Kk Dx W).symm id) Y * Fine.rtensorMat (PJ d) Y) :
    Tm * ((((mB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ * (ιB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ *
        ((1 : Matrix Tb Tb ℂ) ⊗ₖ ((pin ⊗ₖ (1 : Matrix W W ℂ)) * Dm)) * As) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix
          (Equiv.prodAssoc Kk (Pw × W) Y).symm id) =
      (((mB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ * (ιB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ *
        ((1 : Matrix Tb Tb ℂ) ⊗ₖ ((pin ⊗ₖ (1 : Matrix W W ℂ)) * Dm)) * As) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix
          (Equiv.prodAssoc Kk (Pw × W) Y).symm id := by
  set Pn := (pin ⊗ₖ (1 : Matrix W W ℂ)) with hPn
  set Yb := (mB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ * Zs with hYb
  have s2 : (ιB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ * ((1 : Matrix Tb Tb ℂ) ⊗ₖ (Pn * Dm)) =
      ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ (Pn * Dm)) * (ιB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have s1 : ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ (Pn * Dm)) * Zs =
      ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ Pn) * Zs := by
    conv_rhs => rw [← hDZ]
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have s4 : (mB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ * ((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ Pn) =
      ((1 : Matrix Kk Kk ℂ) ⊗ₖ Pn) * (mB ⊗ₖ (1 : Matrix (Dx × W) (Dx × W) ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hC : (mB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ * (ιB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ *
      ((1 : Matrix Tb Tb ℂ) ⊗ₖ (Pn * Dm)) * As = ((1 : Matrix Kk Kk ℂ) ⊗ₖ Pn) * Yb := by
    calc _ = (mB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ * (((ιB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ *
          ((1 : Matrix Tb Tb ℂ) ⊗ₖ (Pn * Dm))) * As) := by simp only [Matrix.mul_assoc]
      _ = (mB ⊗ₖ (1 : Matrix (Pw × W) (Pw × W) ℂ))ᴴ * (((1 : Matrix (Kk × Bx) (Kk × Bx) ℂ) ⊗ₖ Pn) * Zs) := by
          rw [s2, Matrix.mul_assoc, hAs, s1]
      _ = _ := by rw [← Matrix.mul_assoc, s4, Matrix.mul_assoc]
  have h1 : ∑ d, (mD d ⊗ₖ (1 : Matrix W W ℂ)) * (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    rw [mergeSum_kron_one, hD, one_kronecker_one]
  have s5 : Yb = ∑ d, (mD d ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc Kk Dx W).symm id *
      ((mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Yb.submatrix (Equiv.prodAssoc Kk Dx W) id) := by
    apply submatrix_equiv_left_cancel (Equiv.prodAssoc Kk Dx W)
    have hE : ∀ d, ((mD d ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc Kk Dx W).symm id *
        ((mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ * Yb.submatrix (Equiv.prodAssoc Kk Dx W) id)).submatrix
          (Equiv.prodAssoc Kk Dx W) id =
        (mD d ⊗ₖ (1 : Matrix W W ℂ)) * (mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
          Yb.submatrix (Equiv.prodAssoc Kk Dx W) id := by
      intro d
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id, Matrix.submatrix_submatrix,
        Equiv.symm_comp_self, Function.comp_id, Matrix.submatrix_id_id, Matrix.mul_assoc]
    rw [submatrix_finsetSum]
    simp only [hE]
    rw [← Matrix.sum_mul, h1, Matrix.one_mul]
  have hfin : ∀ d, Tm * ((((1 : Matrix Kk Kk ℂ) ⊗ₖ Pn) * ((mD d ⊗ₖ (1 : Matrix W W ℂ)).submatrix
      (Equiv.prodAssoc Kk Dx W).symm id * ((mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        Yb.submatrix (Equiv.prodAssoc Kk Dx W) id))) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix
      (Equiv.prodAssoc Kk (Pw × W) Y).symm id =
      ((((1 : Matrix Kk Kk ℂ) ⊗ₖ Pn) * ((mD d ⊗ₖ (1 : Matrix W W ℂ)).submatrix
      (Equiv.prodAssoc Kk Dx W).symm id * ((mD d ⊗ₖ (1 : Matrix W W ℂ))ᴴ *
        Yb.submatrix (Equiv.prodAssoc Kk Dx W) id))) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix
      (Equiv.prodAssoc Kk (Pw × W) Y).symm id := by
    intro d
    rw [← Matrix.mul_assoc, rtensorMat_mul_kron, ← Matrix.mul_assoc, hT d, Matrix.mul_assoc,
      ← rtensorMat_mul_kron, hPJ d]
  rw [hC, s5, Matrix.mul_sum, ← mergeSum_kron_one, submatrix_finsetSum, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun d _ => hfin d

end Generic

end SymPlGH.Evaluation.Odd.Codes
