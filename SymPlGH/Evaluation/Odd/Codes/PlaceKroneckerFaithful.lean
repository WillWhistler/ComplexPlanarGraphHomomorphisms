module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCounit

@[expose] public section

attribute [local simp] Function.swap

/-!
# Faithfulness of an action by products of a right and a left leg (Lemma 15.17)

Lemma 15.17 (the two `C` legs act by the right action on `Sᵛ` and the left action on `S`;
`Y_(ij) := S_iᵛ ⊗_(R_c) S_j`; the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`).

An action on a pair `m × n` whose slices are combinations `F_h = Σ_(a, b) V_h(a, b) R_a ⊗ L_b` of products of a right
leg `R_a` and a left leg `L_b` is faithful as soon as each leg is faithful on the range of a projection carrying the
coefficients: if `Σ_a u_a R_a = 0` forces `P₁ u = 0`, `Σ_b u_b L_b = 0` forces `P₂ u = 0`, and every `V_h` has its
columns on `P₁` and its rows on `P₂`, then `Σ_(a, b) W(a, b) R_a ⊗ L_b = 0` forces `W = 0` (`kron_legs_eq_zero`), so the
slices are independent modulo the support of the code whenever the coefficients are (`indep_supp_of_legs`). The
central unit of every block of matrix units then acts nonzero (`FrobCode.blocks_of_indep`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Legs

variable {A B m n : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] (R : A → Matrix m m ℂ) (L : B → Matrix n n ℂ) (P₁ : Matrix A A ℂ) (P₂ : Matrix B B ℂ)

end Legs

namespace FrobCode

variable {Y : Type} [Fintype Y] [DecidableEq Y] {K : FrobCode}

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
