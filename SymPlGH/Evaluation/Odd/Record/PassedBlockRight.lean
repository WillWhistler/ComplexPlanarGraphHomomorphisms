module

public import SymPlGH.Even.Record.ResolvedRight
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# A passed central element is a right multiplication through the passage (Lemmas 15.17 and 13.19)

Lemma 15.17 (the product and unit squares carry the block at `i`, and the transported index is used
at the far end of a passage), Lemma 13.19 (the product law of the passage through a word), Lemma 13.27 (the
right action of the reference through the inverse passage of the pair word).

For a passage `c : G ⊗ Y → Y ⊗ G` of an algebra through a word with the product law
`c(x z ⊗ y) = Σ y' ⊗ t s` (`c(z ⊗ y) = Σ y₁ ⊗ s`, `c(x ⊗ y₁) = Σ y' ⊗ t`) and `c cᴴ = 1`, the right multiplication
by `b` after the passage, `(1 ⊗ R_b) c`, is `c` followed by the right multiplication by `b` passed back through the
word, `x ⊗ y ↦ Σ x s ⊗ y''` for `cᴴ(y ⊗ b) = Σ s ⊗ y''` (`passRight`, the right action through `cᴴ` at `b`):
`(1 ⊗ R_b) c = c · passRight b` (`kron_rightMulM_mul_pass`). With `cᴴ c = 1` the conjugate
`cᴴ (1 ⊗ R_b) c` is `passRight b` (`conj_kron_rightMulM`). Every matrix right linear for the right action through
`cᴴ` commutes with `passRight b` (`passRight_comm_of_right`). So at a central `b`, where `L_b = R_b`, every right
linear matrix commutes with the passed left multiplication `cᴴ (1 ⊗ L_b) c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **The right multiplication by `b` through the inverse passage**: `x ⊗ y ↦ Σ x s ⊗ y''` for
`cᴴ(y ⊗ b) = Σ s ⊗ y''`, the right action through `cᴴ` evaluated at `b`. -/
def passRight (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) (b : G → ℂ) : Matrix (G × Y) (G × Y) ℂ :=
  Matrix.of fun p q => ∑ g, rightActThrough m cᴴ p (q, g) * b g

end SymPlGH.Evaluation.Odd.Record
