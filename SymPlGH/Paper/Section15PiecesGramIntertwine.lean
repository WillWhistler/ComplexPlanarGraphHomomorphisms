module

public import SymPlGH.Paper.Section15PiecesHomAssembly

/-!
# The chart Gram matrix commutes with the source actions

For a chart indexed by pairs, left multiplication by `U` acts by
`U ⊗ 1`, and right multiplication by `U` acts by `1 ⊗ Uᵀ`.
Intertwining both the action and its adjoint implies Gram commutation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

/-- Read the coordinates of a vector on pairs as a matrix. -/
def readChartMatrix {K : Type} (x : K × K → ℂ) : Matrix K K ℂ :=
  Matrix.of fun i j => x (i,j)

/-- An intertwiner of both an operator and its adjoint has Gram matrix
commuting with the operator. -/
theorem gram_commute_of_intertwine {D I : Type} [Fintype D] [Fintype I]
    (C : Matrix I D ℂ) (M : Matrix D D ℂ) (N : Matrix I I ℂ)
    (h : C * M = N * C) (hadj : C * Mᴴ = Nᴴ * C) :
    (Cᴴ * C) * M = M * (Cᴴ * C) := by
  have ha := congrArg Matrix.conjTranspose hadj
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at ha
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← ha, Matrix.mul_assoc]

variable {D K : Type} [Fintype D] [Fintype K]

/-- Translate left multiplication of the chart values into a matrix identity. -/
theorem chart_intertwine_left [DecidableEq K]
    (χ : Matrix (K × K) D ℂ) (L : Matrix D D ℂ) (U : Matrix K K ℂ)
    (h : ∀ x, readChartMatrix (χ *ᵥ (L *ᵥ x)) = U * readChartMatrix (χ *ᵥ x)) :
    χ * L = (U ⊗ₖ (1 : Matrix K K ℂ)) * χ := by
  classical
  ext ⟨i,j⟩ t
  rw [kron_one_mul_apply'']
  have ht := h (Pi.single t 1)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at ht
  simpa only [readChartMatrix, Matrix.of_apply, Matrix.col_apply, Matrix.mul_apply]
    using congrArg (fun B : Matrix K K ℂ => B i j) ht

/-- Translate right multiplication of the chart values into a matrix identity.
The second factor acts by the ordinary transpose. -/
theorem chart_intertwine_right [DecidableEq K]
    (χ : Matrix (K × K) D ℂ) (L : Matrix D D ℂ) (U : Matrix K K ℂ)
    (h : ∀ x, readChartMatrix (χ *ᵥ (L *ᵥ x)) = readChartMatrix (χ *ᵥ x) * U) :
    χ * L = ((1 : Matrix K K ℂ) ⊗ₖ Uᵀ) * χ := by
  classical
  ext ⟨i,j⟩ t
  rw [one_kron_mul_apply]
  have ht := h (Pi.single t 1)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at ht
  simpa only [readChartMatrix, Matrix.of_apply, Matrix.col_apply, Matrix.mul_apply,
    Matrix.transpose_apply, mul_comm] using congrArg (fun B : Matrix K K ℂ => B i j) ht

/-- Gram commutation for a left action on matrix-valued chart coordinates. -/
theorem gram_commute_of_chart_left
    (χ : Matrix (K × K) D ℂ) (L : Matrix D D ℂ) (U : Matrix K K ℂ)
    (h : ∀ x, readChartMatrix (χ *ᵥ (L *ᵥ x)) = U * readChartMatrix (χ *ᵥ x))
    (hadj : ∀ x, readChartMatrix (χ *ᵥ (Lᴴ *ᵥ x)) = Uᴴ * readChartMatrix (χ *ᵥ x)) :
    (χᴴ * χ) * L = L * (χᴴ * χ) := by
  classical
  refine gram_commute_of_intertwine χ L _ (chart_intertwine_left χ L U h) ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact chart_intertwine_left χ Lᴴ Uᴴ hadj

/-- Gram commutation for a right action on matrix-valued chart coordinates. -/
theorem gram_commute_of_chart_right
    (χ : Matrix (K × K) D ℂ) (L : Matrix D D ℂ) (U : Matrix K K ℂ)
    (h : ∀ x, readChartMatrix (χ *ᵥ (L *ᵥ x)) = readChartMatrix (χ *ᵥ x) * U)
    (hadj : ∀ x, readChartMatrix (χ *ᵥ (Lᴴ *ᵥ x)) = readChartMatrix (χ *ᵥ x) * Uᴴ) :
    (χᴴ * χ) * L = L * (χᴴ * χ) := by
  classical
  refine gram_commute_of_intertwine χ L _ (chart_intertwine_right χ L U h) ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  exact chart_intertwine_right χ Lᴴ Uᴴ hadj

end SymPlGH.Paper.Section15Steps

