module

public import SymPlGH.Evaluation.Structural.CodeNatural
public import SymPlGH.Evaluation.Structural.CodeLaws

/-!
# Three rails and the double passage of a strand around the pair

See Lemma 17.6. On three strands `V ⊗ (V ⊗ V)`, `R₁₂` and `R₂₃` are the four-cycle on the first
two and on the last two rails. The double passage `c_(C,V) c_(V,C)` of a strand around the pair is
`R₁₂ R₂₃ R₂₃ R₁₂` (`doublePass_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An operator on the first two of three rails. -/
def rail12 (X : Matrix (V × V) (V × V) ℂ) : Matrix (V × (V × V)) (V × (V × V)) ℂ :=
  fun p q => X (p.1, p.2.1) (q.1, q.2.1) * if p.2.2 = q.2.2 then 1 else 0

/-- An operator on the last two of three rails. -/
def rail23 (X : Matrix (V × V) (V × V) ℂ) : Matrix (V × (V × V)) (V × (V × V)) ℂ :=
  fun p q => (if p.1 = q.1 then 1 else 0) * X p.2 q.2

/-- The coefficient on the third rail at indices `u, v` of the first two. -/
def rail3Coef (W : Matrix (V × (V × V)) (V × (V × V)) ℂ) (u v : V × V) : Matrix V V ℂ :=
  fun k k' => W (u.1, (u.2, k)) (v.1, (v.2, k'))

/-- An operator on the third rail. -/
def rail3 (Z : Matrix V V ℂ) : Matrix (V × (V × V)) (V × (V × V)) ℂ :=
  fun p q => (if p.1 = q.1 ∧ p.2.1 = q.2.1 then 1 else 0) * Z p.2.2 q.2.2

/-- `rail12 X` is `X ⊗ₖ 1`, reassociated. -/
theorem rail12_eq (X : Matrix (V × V) (V × V) ℂ) :
    rail12 X = (X ⊗ₖ (1 : Matrix V V ℂ)).submatrix (Equiv.prodAssoc V V V).symm
      (Equiv.prodAssoc V V V).symm := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp [rail12, kroneckerMap_apply, Matrix.one_apply]

/-- `rail23 X` is `1 ⊗ₖ X`. -/
theorem rail23_eq (X : Matrix (V × V) (V × V) ℂ) : rail23 X = (1 : Matrix V V ℂ) ⊗ₖ X := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp [rail23, kroneckerMap_apply, Matrix.one_apply]

/-- `rail12` is multiplicative. -/
theorem rail12_mul (X Y : Matrix (V × V) (V × V) ℂ) : rail12 X * rail12 Y = rail12 (X * Y) := by
  rw [rail12_eq, rail12_eq, rail12_eq, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

/-- `rail23` is multiplicative. -/
theorem rail23_mul (X Y : Matrix (V × V) (V × V) ℂ) : rail23 X * rail23 Y = rail23 (X * Y) := by
  rw [rail23_eq, rail23_eq, rail23_eq, ← mul_kronecker_mul, Matrix.one_mul]

/-- `rail12 X` commutes with `rail3 Z`. -/
theorem rail12_rail3_comm (X : Matrix (V × V) (V × V) ℂ) (Z : Matrix V V ℂ) :
    rail12 X * rail3 Z = rail3 Z * rail12 X := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [rail12, rail3, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2, mul_comm]

/-- A matrix times `rail3 Z`, entrywise. -/
theorem mul_rail3_apply (W : Matrix (V × (V × V)) (V × (V × V)) ℂ) (Z : Matrix V V ℂ)
    (p : V × (V × V)) (i j k : V) :
    (W * rail3 Z) p (i, (j, k)) = (rail3Coef W (p.1, p.2.1) (i, j) * Z) p.2.2 k := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rail3, rail3Coef, ite_and, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- `rail3 Z` times a matrix, entrywise. -/
theorem rail3_mul_apply (W : Matrix (V × (V × V)) (V × (V × V)) ℂ) (Z : Matrix V V ℂ)
    (i j k : V) (q : V × (V × V)) :
    (rail3 Z * W) (i, (j, k)) q = (Z * rail3Coef W (i, j) (q.1, q.2.1)) k q.2.2 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rail3, rail3Coef, ite_and, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- An operator whose third-rail coefficients commute with `Z` commutes with `Z` on the third
rail. -/
theorem commute_rail3 (W : Matrix (V × (V × V)) (V × (V × V)) ℂ) (Z : Matrix V V ℂ)
    (h : ∀ u v, rail3Coef W u v * Z = Z * rail3Coef W u v) : W * rail3 Z = rail3 Z * W := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  rw [mul_rail3_apply, rail3_mul_apply]
  exact congrFun (congrFun (h (i, j) (i', j')) k) k'

end SymPlGH.Evaluation.Structural
