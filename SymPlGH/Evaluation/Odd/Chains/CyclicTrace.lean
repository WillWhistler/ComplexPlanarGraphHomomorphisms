module

public import SymPlGH.Evaluation.Odd.Chains.RefTrace
public import SymPlGH.Evaluation.Odd.Chains.BalancedIso

/-!
# The Frobenius trace of a cyclic algebra of matrices is the matrix trace

See Section 43 (the special dagger Frobenius normalization; its trace is the regular trace).

For a star algebra `A` of matrices on `ℂ^n` with a vector `u` such that `a ↦ a u` is a bijection from `A`
onto `ℂ^n` (the regular representation of `A` is its representation on `ℂ^n`), the trace of the Frobenius
normalization is the matrix trace (`RefFrobenius.tau_eq_matrix_trace`): `τ` is the trace of left
multiplication (`tau_eq_trace`), and `a ↦ a u` carries left multiplication by `x` to `x` itself.

`RefBimodule.trace_balancing_of_free_left`: if the left action of the second factor has trace `c τ`, the
balancing projection has trace `c dim M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix MulOpposite

namespace RefFrobenius

variable {n : Type} [Fintype n] [DecidableEq n] {A : StarSubalgebra ℂ (Matrix n n ℂ)}

/-- **The Frobenius trace of a cyclic algebra of matrices is the matrix trace.** -/
theorem tau_eq_matrix_trace (F : RefFrobenius A) (u : n → ℂ)
    (hu : Function.Bijective fun a : A => (a : Matrix n n ℂ) *ᵥ u) (x : A) :
    F.τ x = (x : Matrix n n ℂ).trace := by
  let ev : A →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun a => (a : Matrix n n ℂ) *ᵥ u
      map_add' := fun a b => by simp [Matrix.add_mulVec]
      map_smul' := fun c a => by simp [Matrix.smul_mulVec] }
  let e : A ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.ofBijective ev hu
  have hconj : e.conj (LinearMap.mulLeft ℂ x) = Matrix.toLin' (x : Matrix n n ℂ) := by
    apply LinearMap.ext
    intro v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply]
    change ((x * a : A) : Matrix n n ℂ) *ᵥ u = (x : Matrix n n ℂ) *ᵥ ((a : Matrix n n ℂ) *ᵥ u)
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [F.tau_eq_trace, ← LinearMap.trace_conj' _ e, hconj, Matrix.trace_toLin'_eq]

end RefFrobenius

namespace RefBimodule

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (M N : RefBimodule K)

/-- **The trace of the balancing projection when `N` is free as a left module.** -/
theorem trace_balancing_of_free_left (F : RefFrobenius K) (c : ℂ)
    (h : ∀ x, (N.left x).trace = c * F.τ x) :
    (M.balancing N F.toSeparability).trace = c * Fintype.card M.ι := by
  rw [trace_balancing]
  have e1 : ∑ i, (M.right (op (F.toSeparability.x i))).trace * (N.left (F.toSeparability.y i)).trace =
      c * (M.right (op (∑ i, F.τ (F.b i * 1) • F.b i))).trace := by
    rw [Finset.op_sum, map_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (M.right (op (F.b i))).trace * (N.left (F.b i)).trace = _
    rw [h, op_smul, map_smul, Matrix.trace_smul, mul_one, smul_eq_mul]
    ring
  rw [e1, F.expand, op_one, map_one, Matrix.trace_one]

end RefBimodule

end SymPlGH.Evaluation.Odd.Chains
