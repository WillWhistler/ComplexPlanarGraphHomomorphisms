module

public import PlanarHom.BooleanMatrix

/-!
# Boolean kernels in their Walsh coordinates

The Walsh spectrum is a convenient exact coordinate presentation
for real convolution matrices. Products and powers act pointwise
on the spectrum, including the zeroth power.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean
open scoped Classical BigOperators Matrix

variable {d : ℕ}

/-- The convolution matrix with the displayed Walsh eigenvalues. -/
def walshGridKernel (value : Cube d → ℝ) : Matrix (Cube d) (Cube d) ℝ :=
  ((2 : ℝ) ^ d)⁻¹ • (walshMatrix d * Matrix.diagonal value * walshMatrix d)

/-- The Walsh grid kernel at `(x, y)` is `2⁻ᵈ` times the sum over `b` of `value b` times the
    characters of `b` at `x` and `y`. -/
theorem walshGridKernel_apply (value : Cube d → ℝ) (x y : Cube d) :
    walshGridKernel value x y =
      ((2 : ℝ) ^ d)⁻¹ * ∑ b, value b * character b x * character b y := by
  rw [walshGridKernel,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.mul_diagonal]
  change character x b * value b * character b y = _
  rw [character_symm x b,mul_comm (character b x) (value b)]

/-- The Walsh kernel is diagonalized by the Walsh matrix. -/
theorem walshGridKernel_mul_walshMatrix (value : Cube d → ℝ) :
    walshGridKernel value * walshMatrix d = walshMatrix d * Matrix.diagonal value := by
  let q : ℝ := (2 : ℝ) ^ d
  rw [walshGridKernel,Matrix.smul_mul,Matrix.mul_assoc,walshMatrix_mul_self,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,inv_mul_cancel₀ (show q ≠ 0 by positivity),one_smul]

/-- An exact eigenvector law uniquely determines the Walsh kernel. -/
theorem eq_walshGridKernel_of_mul_walshMatrix
    (A : Matrix (Cube d) (Cube d) ℝ) (value : Cube d → ℝ)
    (read : A * walshMatrix d = walshMatrix d * Matrix.diagonal value) :
    A = walshGridKernel value := by
  have eq := congrArg (· * walshMatrix d) (read.trans (walshGridKernel_mul_walshMatrix value).symm)
  simp only [Matrix.mul_assoc,walshMatrix_mul_self,Matrix.mul_smul,Matrix.mul_one] at eq
  exact smul_right_injective _ (by positivity : (2 : ℝ) ^ d ≠ 0) eq

/-- Walsh grid kernels multiply pointwise. -/
theorem walshGridKernel_mul (A B : Cube d → ℝ) :
    walshGridKernel A * walshGridKernel B = walshGridKernel (A * B) := by
  apply eq_walshGridKernel_of_mul_walshMatrix
  rw [Matrix.mul_assoc,walshGridKernel_mul_walshMatrix,← Matrix.mul_assoc,
    walshGridKernel_mul_walshMatrix,Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  rfl

/-- The Walsh kernel of the constant spectrum one is the identity. -/
theorem walshGridKernel_one :
    walshGridKernel (1 : Cube d → ℝ) = 1 := by
  symm
  apply eq_walshGridKernel_of_mul_walshMatrix
  simp

/-- The `n`-th power of a Walsh grid kernel is the Walsh grid kernel of the `n`-th power. -/
theorem walshGridKernel_pow (A : Cube d → ℝ) (n : ℕ) :
    walshGridKernel A ^ n = walshGridKernel (A ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,walshGridKernel_one]
  | succ n ih => rw [pow_succ,pow_succ,ih,walshGridKernel_mul]

/-- The tensor is a Walsh grid kernel. -/
theorem tensor_eq_walshGridKernel (ρ : Fin d → ℝ) :
    Matrix.of (tensor ρ) = walshGridKernel (eigenvalue ρ) :=
  eq_walshGridKernel_of_mul_walshMatrix _ _ (tensor_mul_walshMatrix ρ)

/-- A Walsh grid kernel has uniform diagonal. -/
theorem walshGridKernel_diagonal_uniform (value : Cube d → ℝ) (x y : Cube d) :
    walshGridKernel value x x = walshGridKernel value y y := by
  have read (z : Cube d) :
      walshGridKernel value z z = ((2 : ℝ) ^ d)⁻¹ * ∑ b, value b := by
    rw [walshGridKernel_apply]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc,character_mul_self,mul_one]
  rw [read,read]

end SymPlGH.TwoSorted
