module

public import SymPlGH.Evaluation.Odd.Chains.BimCategory
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The trace of the Frobenius normalization is the regular trace

The special dagger Frobenius normalization. The orthonormal basis `b`
of a `RefFrobenius` is a basis of the algebra (`RefFrobenius.basis`) with coordinates `τ(b_i y)`, and
`τ` is the trace of left multiplication (`RefFrobenius.tau_eq_trace`): the matrix of `y ↦ x y` has
diagonal entries `τ(b_i x b_i) = τ(x b_i²)`, which sum to `τ(x)` since `∑ b_i² = 1`. In particular
the normalization is determined by the algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Module

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)

namespace RefFrobenius

/-- The orthonormal family of the reference is linearly independent. -/
theorem b_linearIndependent : LinearIndependent ℂ F.b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun y => F.τ (F.b j * y)) hc
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, F.orthonormal, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_zero,
    map_zero] at h
  simpa [eq_comm] using h

/-- The orthonormal family spans the reference. -/
theorem b_span : ⊤ ≤ Submodule.span ℂ (Set.range F.b) := by
  intro y _
  rw [← F.expand y]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The orthonormal basis as a basis of the algebra.** -/
def basis : Basis (Fin F.k) ℂ K := Basis.mk F.b_linearIndependent F.b_span

/-- The basis of the reference is the orthonormal family `b`. -/
theorem basis_apply (i : Fin F.k) : F.basis i = F.b i := Basis.mk_apply _ _ _

/-- The coordinates of `y` in the orthonormal basis are `τ (b i * y)`. -/
theorem basis_repr (y : K) (i : Fin F.k) : F.basis.repr y i = F.τ (F.b i * y) := by
  have h : F.basis.equivFun.symm (fun i => F.τ (F.b i * y)) = y := by
    rw [Basis.equivFun_symm_apply]
    simp only [basis_apply]
    exact F.expand y
  have e := congrFun (F.basis.equivFun.apply_symm_apply (fun i => F.τ (F.b i * y))) i
  rw [h, Basis.equivFun_apply] at e
  exact e

/-- **The trace of the normalization is the trace of left multiplication.** -/
theorem tau_eq_trace (x : K) : F.τ x = LinearMap.trace ℂ K (LinearMap.mulLeft ℂ x) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ F.basis, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, basis_apply,
    basis_repr]
  have h : ∀ i, F.τ (F.b i * (x * F.b i)) = F.τ (x * (F.b i * F.b i)) := by
    intro i
    rw [F.trace_comm, mul_assoc]
  simp only [h, ← map_sum, ← Finset.mul_sum, F.sum_sq, mul_one]

end RefFrobenius

end SymPlGH.Evaluation.Odd.Chains
