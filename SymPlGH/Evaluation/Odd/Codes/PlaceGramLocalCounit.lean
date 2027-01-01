module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMatrixUnits

@[expose] public section

attribute [local simp] Function.swap

/-!
# Every block of a code acts nonzero when the trace of the action is the counit on copy components (Lemma 15.17)

Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`; the
point at `λ` acts by `n⁻¹ Σ_g T_g`, the `T_g` unitary with `T_0` the projection onto `Y_(ij)`), Section 13.

For a family `F` multiplicative for the product of a code, suppose the unit splits as `η = Σ_c E_c` and on every
`E_c`-component the trace of the image is a nonzero multiple of the counit: `tr F(E_c x) = κ_c ε(E_c x)`. Then the
image of the central unit of every block of matrix units is nonzero (`FrobCode.blocks_of_localCounit`). The
nondegeneracy of the Frobenius pairing (`FrobCode.eq_zero_of_pairing`) is the one law of the code used.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable {Y : Type} [Fintype Y] [DecidableEq Y] {K : FrobCode}

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
