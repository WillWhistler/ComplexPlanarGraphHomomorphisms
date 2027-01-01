module

public import SymPlGH.Evaluation.Structural.Atoms
public import SymPlGH.Evaluation.Structural.CodeBasis

/-!
# The code `K = vec D` and its orthonormal basis

See Theorem 17.5: `e_a := vec P_a / √d` is an orthonormal basis of
`K = vec D`; `P_K` is the projection onto `K`. Here `vec Z (x, y) = Z(x, y)` on the pair. The
matrix product of the pair, `m_C (vec Z₁ ⊗ vec Z₂) = vec (Z₁ Z₂)`, restricted to `K` is
`d^(-1/2)` times the coordinate product of the basis (`matProd_basis`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The isometry `U e_a = e_a = vec P_a / √d` onto the code. -/
def codeIso : Matrix (Fin n × Fin n) C.A ℂ := fun p a => C.P a p.1 p.2 / Real.sqrt C.d

/-- The square root of `d` is nonzero. -/
theorem sqrt_d_ne_zero : (Real.sqrt C.d : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt C.d := Real.sqrt_pos.mpr (by exact_mod_cast C.d_pos)
  exact_mod_cast this.ne'

/-- The square of the square root of `d` is `d`. -/
theorem sqrt_d_sq : (Real.sqrt C.d : ℂ) * (Real.sqrt C.d : ℂ) = C.d := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by exact_mod_cast C.d_pos.le)]
  simp

/-- The basis `e_a` is orthonormal. -/
theorem codeIso_isometry : (codeIso C)ᴴ * codeIso C = 1 := by
  ext a b
  have hd := sqrt_d_ne_zero C
  have key : ∑ p : Fin n × Fin n, star (C.P a p.1 p.2) * C.P b p.1 p.2 = (C.P a * C.P b).trace := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [trace, diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have := congrFun (congrFun (C.herm a) y) x
    rw [conjTranspose_apply] at this
    rw [this]
  have e : ((codeIso C)ᴴ * codeIso C) a b =
      (∑ p : Fin n × Fin n, star (C.P a p.1 p.2) * C.P b p.1 p.2) /
        ((Real.sqrt C.d : ℂ) * (Real.sqrt C.d : ℂ)) := by
    simp only [codeIso, Matrix.mul_apply, conjTranspose_apply, star_div₀, Complex.star_def,
      Complex.conj_ofReal]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp
  rw [e, key, C.atom_mul, sqrt_d_sq C]
  split_ifs with h
  · subst h; rw [C.rank, div_self C.d_ne_zero, one_apply_eq]
  · rw [trace_zero, zero_div, one_apply_ne h]

end SymPlGH.Evaluation.Structural
