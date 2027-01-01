module

public import SymPlGH.Evaluation.Odd.Record.MarkedMarginalPassed

/-!
# The plain first marginal from a factorized centre action (Lemma 15.17)

Lemma 15.17 (the comparison reader as the passed partition of the actions of its points;
the first position map natural for the code passages).

If the slices of the centre action factor through its first passage, `r_z = Σ_k (N_k ⊗ 1)(S_Z(k, z) ⊗ 1)` (the turned
action read at the copied row), the middles are the combinations `N_k ⊗ 1 = Σ_h f(h, k) M_h` of the
actions of the comparison points in the middle (0i), and `f` carries the passages,
`Σ_ℓ f(h, ℓ) S_Z(ℓ, z) = Σ_y f(y, z) S_J(h, y)`, then the slices are the plain marginal of the passed comparison slices:
`r_z = Σ_y f(y, z) Σ_k M_k (S_J(k, y) ⊗ 1)` (`plain_of_factor`). No isometry of the passages is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open ComplexRecordData (codeBlock)
open scoped Kronecker

variable {Y₁ Y₂ HZ HJ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype HZ]
  [DecidableEq HZ] [Fintype HJ] [DecidableEq HJ]

/-- **The plain first marginal from a factorized centre action**:
`r_z = Σ_k (N_k ⊗ 1)(S_Z(k, z) ⊗ 1)`, `N_k ⊗ 1 = Σ_h f(h, k) M_h` and the passage square of `f` give
`r_z = Σ_y f(y, z) Σ_k M_k (S_J(k, y) ⊗ 1)`. -/
theorem plain_of_factor (SZ : Matrix (Y₁ × HZ) (HZ × Y₁) ℂ) (SJ : Matrix (Y₁ × HJ) (HJ × Y₁) ℂ)
    (r : HZ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (N : HZ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (M : HJ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (f : HJ → HZ → ℂ)
    (hr : ∀ z, r z = ∑ k, N k * (codeBlock SZ k z ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))
    (hmid : ∀ k, N k = ∑ h, f h k • M h)
    (hsq : ∀ h z, ∑ l, f h l • codeBlock SZ l z = ∑ y, f y z • codeBlock SJ h y) (z : HZ) :
    r z = ∑ y, f y z • ∑ k, M k * (codeBlock SJ k y ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
  have hL : ∑ k, N k * (codeBlock SZ k z ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      ∑ h, M h * ((∑ l, f h l • codeBlock SZ l z) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    simp only [hmid, kron_one_sum_smul, Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_comm
  have hR : ∑ y, f y z • ∑ k, M k * (codeBlock SJ k y ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      ∑ h, M h * ((∑ y, f y z • codeBlock SJ h y) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    simp only [kron_one_sum_smul, Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul]
    exact Finset.sum_comm
  rw [hr z, hL, hR]
  exact Finset.sum_congr rfl fun h _ => by rw [hsq h z]

end SymPlGH.Evaluation.Odd.Record
