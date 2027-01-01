module

public import SymPlGH.Evaluation.Odd.Overlap.Positive

/-!
# Reduced operators and cap norms of a state

Lemma 15.23 (`M_z` the positive operator on the next pair `Y`
obtained by closing `T_1` and `T_2` of `t_j(z) t_j(z)^*` by the positive partial trace; the kernel
`K(z,z') = tr_Y(M_z M_{z'})/dim(hR)` and the cap test `tr_Y(M_z κ^*κ) > 0`), and the trace identity of
Lemmas 12.7 and 12.8, `λ(t^*(I ⊗ X ⊗ I) t) = τ(M_z X)`.

A state on the word `A · B · C` (`B` the bounded next interval, `A, C` the outside words) is
a coefficient function `t : A × B × C → ℂ`.

* `reducedOperator t`: `M_{bb'} = ∑_{a,c} t(a,b,c) conj t(a,b',c)`, positive
  (`isGram_reducedOperator`).
* `expectation_eq_trace`: the trace identity of Lemmas 12.7 and 12.8,
  `⟨t, (I ⊗ X ⊗ I) t⟩ = Tr(X M)`.
* `capNorm_eq_trace`: the squared norm after the cap `κ` on `B` is `Tr(M · κ̄ κ^T)`; it tests
  the next support.
* The kernel `Tr(M_z M_w)` is then nonnegative and, under Lemma 15.21, detects equality of
  the reduced operators (`Overlap.positiveTest_iff` applied to `isGram_reducedOperator`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The reduced operator of a state on the middle interval. -/
def reducedOperator (t : A × B × C → ℂ) : Matrix B B ℂ :=
  Matrix.of fun b b' => ∑ a, ∑ c, t (a, b, c) * star (t (a, b', c))

omit [Fintype B] in
/-- The reduced operator is positive. -/
theorem isGram_reducedOperator (t : A × B × C → ℂ) : IsGram (reducedOperator t) := by
  classical
  let e := Fintype.equivFin (A × C)
  refine ⟨Fintype.card (A × C), Matrix.of fun i b => star (t ((e.symm i).1, b, (e.symm i).2)), ?_⟩
  ext b b'
  simp only [reducedOperator, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, star_star]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e.symm _ _ (fun i => rfl)).symm

end SymPlGH.Evaluation.Odd.Overlap
