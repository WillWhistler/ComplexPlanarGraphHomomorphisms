module

public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# The endomorphism letter `End(V)` as a special dagger Frobenius algebra (Section 44)

Lemma 15.16: the special host product is the opened composition divided by `q^{1/2}`, special with the unit
`q^{1/2} I` of squared norm `q² = dim End(V_s)`; the rank of `z_c` is `m d_α` in every block.

The letter `End(V)` has coordinates `V × V` (matrix entries). Its special product is composition
divided by `q^{1/2}`, `q = |V|`, with unit `q^{1/2} I` (`matrixLetterMul`, `matrixLetterUnit`):

* `matrixLetter_specialDaggerFrobenius`: a special dagger Frobenius algebra;
* `matrixLetter_unitNormSq`: the unit has squared norm `q² = dim End(V)`;
* `matrixLetter_oneLeg`: the one-code-leg identity for right multiplication by `P`,
  `μ (R_P ⊗ I) μ^* = (Tr P / q) I`. For a projection of rank `q / h` this is `h^{-1} I`, the input
  of the rank fraction in `E_s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The scale `q^{-1/2}` of the special product of `End(V)`. -/
def matrixLetterScale (V : Type) [Fintype V] : ℂ := ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹

/-- The special product of `End(V)`: composition divided by `q^{1/2}`. -/
def matrixLetterMul (V : Type) [Fintype V] [DecidableEq V] : Matrix (V × V) ((V × V) × (V × V)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ q.2.2 = p.2 then matrixLetterScale V else 0

/-- The unit `q^{1/2} I` of the special product. -/
def matrixLetterUnit (V : Type) [Fintype V] [DecidableEq V] : Matrix (V × V) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) else 0

/-- Right multiplication by `P` on `End(V)`, `X ↦ X P`. -/
def matrixRightMul (P : Matrix V V ℂ) : Matrix (V × V) (V × V) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then P q.2 p.2 else 0

omit [DecidableEq V] in
/-- The scale of the matrix letter is `1/√|V|`. -/
theorem matrixLetterScale_mul_sqrt [Nonempty V] :
    matrixLetterScale V * ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) = 1 := by
  have hq : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hs : ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  exact inv_mul_cancel₀ hs

omit [DecidableEq V] in
/-- `|V|` times the squared modulus of the matrix letter scale is one. -/
theorem matrixLetterScale_sq [Nonempty V] :
    (Fintype.card V : ℂ) * (matrixLetterScale V * star (matrixLetterScale V)) = 1 := by
  have hq : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hs : (Real.sqrt (Fintype.card V)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have sq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
    Real.mul_self_sqrt hq.le
  simp only [matrixLetterScale, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, sq]
  push_cast
  exact mul_inv_cancel₀ (by exact_mod_cast hq.ne')

/-- **`End(V)` with composition divided by `q^{1/2}` is special dagger Frobenius.** -/
theorem matrixLetter_specialDaggerFrobenius [Nonempty V] :
    SpecialDaggerFrobeniusMatrix (matrixLetterMul V) (matrixLetterUnit V) 1 where
  leftUnit := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [matrixLetterMul, matrixLetterUnit, insertLeftUnit, Matrix.mul_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id]
    simp only [ite_and, Prod.mk.injEq, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
      ite_true]
    rw [matrixLetterScale_mul_sqrt]
    split_ifs <;> simp_all
  rightUnit := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [matrixLetterMul, matrixLetterUnit, insertRightUnit, Matrix.mul_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id]
    simp only [ite_and, Prod.mk.injEq, mul_ite, ite_mul, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
      ite_true]
    rw [matrixLetterScale_mul_sqrt]
    split_ifs <;> simp_all
  assoc := by
    ext ⟨a, b⟩ ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨a₃, b₃⟩⟩
    simp only [matrixLetterMul, multiplyFirstPair, Matrix.mul_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      Equiv.prodAssoc_symm_apply]
    simp only [ite_and, Prod.mk.injEq, mul_ite, ite_mul, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
      ite_true]
    split_ifs <;> simp_all
  special := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [matrixLetterMul, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_prod_type, apply_ite (star : ℂ → ℂ), star_zero]
    simp only [ite_and, Prod.mk.injEq, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
      ite_true]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, matrixLetterScale_sq]
    split_ifs <;> simp_all
  frobenius := by
    ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ⟨⟨a₃, b₃⟩, ⟨a₄, b₄⟩⟩
    simp only [matrixLetterMul, multiplyFirstPair, Matrix.mul_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, id,
      Equiv.prodAssoc_symm_apply, Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ), star_zero]
    simp only [ite_and, Prod.mk.injEq, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
      ite_true, apply_ite (star : ℂ → ℂ), star_zero]
    split_ifs <;> simp_all [mul_comm]

/-- **The unit of `End(V)` has squared norm `q² = dim End(V)`.** -/
theorem matrixLetter_unitNormSq :
    ((matrixLetterUnit V)ᴴ * matrixLetterUnit V) () () = Fintype.card (V × V) := by
  simp only [matrixLetterUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, apply_ite (star : ℂ → ℂ), star_zero, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- **The one-code-leg identity of `End(V)`**: `μ (R_P ⊗ I) μ^* = (Tr P / q) I`. -/
theorem matrixLetter_oneLeg [Nonempty V] (P : Matrix V V ℂ) :
    matrixLetterMul V * (matrixRightMul P ⊗ₖ (1 : Matrix (V × V) (V × V) ℂ)) * (matrixLetterMul V)ᴴ =
      (P.trace * (Fintype.card V : ℂ)⁻¹) • 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [matrixLetterMul, matrixRightMul, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
    apply_ite (star : ℂ → ℂ), star_zero, ite_and, Prod.mk.injEq, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, ite_true]
  have sc : matrixLetterScale V * star (matrixLetterScale V) = (Fintype.card V : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_right matrixLetterScale_sq
  have key : ∑ x, matrixLetterScale V * P x x * star (matrixLetterScale V) =
      P.trace * (Fintype.card V : ℂ)⁻¹ := by
    rw [← sc, Matrix.trace, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.diag]; ring
  rw [key]
  split_ifs <;> simp_all

end SymPlGH.Evaluation.Odd.Structure
