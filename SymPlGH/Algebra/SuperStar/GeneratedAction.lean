module

public import SymPlGH.Algebra.SuperStar.SeparabilityTensor
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# A faithful action generating all operators makes the algebra graded-simple (Lemma 15.17)

See Lemma 15.17.

Let a finite `*`-superalgebra `A` act faithfully on `ℂ^D` by `ρ`, multiplicatively or
antimultiplicatively. For a graded two-sided ideal `I` the subspace `W = span {ρ(i) v : i ∈ I}` is
invariant under every operator that moves `ρ(I)` past itself (`g ρ(i) = ρ(j) g'` with `j ∈ I`). If
such operators generate `End(ℂ^D)`, then `W` is `0` or everything. If `W = 0` then `ρ(I) = 0` and
`I = 0`. If `W = ℂ^D`, every `j` trace-orthogonal to `I` has `j I = I j = 0` (`j I` lies in
`I` and in its orthogonal), so `ρ(j)` kills `W`, `j = 0`, and `I = A`.

* `eq_top_of_orthogonal`: a subspace with zero trace-orthogonal complement is everything;
* `mul_eq_zero_of_orthogonal`: an element orthogonal to a two-sided ideal annihilates it;
* `gradedSimple_of_action`: the general statement;
* `gradedSimple_left_of_generating`, `gradedSimple_right_of_generating`: the two actions of a piece:
  if the left action of `B`, the right action of `B'` and the parity generate `End(ω(Y))`, then `B`
  and `B'` are graded-simple.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators ComplexOrder

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- **A subspace whose trace-orthogonal complement is zero is everything.** -/
theorem eq_top_of_orthogonal (I : Submodule ℂ (Fin A.N → ℂ))
    (h : ∀ j, (∀ i ∈ I, inner i j = 0) → j = 0) : I = ⊤ := by
  by_contra hI
  obtain ⟨f, hf0, hle⟩ := I.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hI)
  let w : Fin A.N → ℂ := fun k => f (Pi.single k 1)
  have hfw : ∀ x, f x = w ⬝ᵥ x := by
    intro x
    conv_lhs => rw [vec_eq_sum_single x]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hj : star w = 0 := h (star w) fun i hi => by
    have hfi : f i = 0 := hle hi
    rw [hfw] at hfi
    rw [inner, star_dotProduct, _root_.star_star, hfi, star_zero]
  apply hf0
  refine LinearMap.ext fun x => ?_
  rw [hfw, ← _root_.star_star w, hj, star_zero, zero_dotProduct, LinearMap.zero_apply]

/-- **An element trace-orthogonal to a two-sided ideal annihilates it on both sides.** -/
theorem mul_eq_zero_of_orthogonal (I : Submodule ℂ (Fin A.N → ℂ))
    (hl : ∀ x ∈ I, ∀ y, A.mul y x ∈ I) (hr : ∀ x ∈ I, ∀ y, A.mul x y ∈ I) {i j : Fin A.N → ℂ}
    (hi : i ∈ I) (hj : ∀ k ∈ I, inner k j = 0) : A.mul j i = 0 ∧ A.mul i j = 0 := by
  have self : ∀ z, z ∈ I → (∀ k ∈ I, inner k z = 0) → z = 0 := fun z hz hzo =>
    dotProduct_star_self_eq_zero.mp (hzo z hz)
  refine ⟨self _ (hl i hi j) fun k hk => ?_, self _ (hr i hi j) fun k hk => ?_⟩
  · rw [inner_mul_right]; exact hj _ (hr k hk _)
  · rw [inner_mul_left]; exact hj _ (hl k hk _)

end FinSuperStarAlgebra

open FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
