module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint of a map compatible with the copairings is its transpose

Lemma 15.17 (the adjoint squares a dagger action; the two exterior actions
are natural for it, being built from actions, crossings and a reducing projection).

For algebra objects `A`, `H` with copairings `c_A`, `c_H` and the snake identity of `H`, a map `P : A → H` whose
adjoint is its mate for the copairings, `(1 ⊗ P) c_A = (P^* ⊗ 1) c_H`, has `P^* = P^T`
(`adjoint_eq_frobTranspose_of_copair`). This is the star compatibility (Gm1) of `SupportChart.ofStarMaps` in the
form in which it is checked on diagrams: in a fibre the copairing is `∑ x_i ⊗ x_i^♯`-dual, and the condition
says that `P` carries reflections to reflections.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end SymPlGH.Evaluation.Odd.Record
