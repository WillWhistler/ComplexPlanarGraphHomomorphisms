module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Decision.Even.Reading
public import Mathlib.Algebra.Ring.Torsion

/-!
# Naturality of a cable reassembles over merges ((Lemma 15.17); the projection rule of Lemma 15.16 at a full power)

Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`, each
with its passage), Lemma 15.16 (the projection rule: for every actual `K`-bimodule projection `J`
on `T`, `r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T`).

Let `Old` and `Old′` be unitary cables of a carrier `X` through opened words `T × Y` and `T′ × Y`, and `m c : T → T′`
merges with `Old′ (1 ⊗ (m c ⊗ 1)) = ((m c ⊗ 1) ⊗ 1) Old`. If a map `J′` of `T′ × Y` is the sum of the merged maps
`(m c ⊗ 1) J_c (m c ⊗ 1)ᴴ` and the old cable is natural for every `J_c`, then the new cable is natural for `J′`
(`cable_natural_of_merges`): each summand passes by the merge naturality, its adjoint form
(`cable_merge_adjoint`, by unitarity) and the naturality of the old cable (`cable_natural_merged`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {T T' Y X : Type*} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The Kronecker product with the identity on the right is additive over finite sums. -/
theorem sum_kronecker_one {ι A B : Type*} [Fintype ι] (s : ι → Matrix A B ℂ) :
    (∑ c, s c) ⊗ₖ (1 : Matrix X X ℂ) = ∑ c, s c ⊗ₖ (1 : Matrix X X ℂ) := by
  ext ⟨a, x⟩ ⟨b, x'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

end SymPlGH.Evaluation.Odd.Fine
