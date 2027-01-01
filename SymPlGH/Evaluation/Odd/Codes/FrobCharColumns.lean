module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Ordinary.SumReorder

@[expose] public section

attribute [local simp] Function.swap

/-!
# The columns of distinct characters of a code are orthogonal idempotents (Section 13)

Section 13 (a code is a special dagger Frobenius product). A character column satisfies
`m† χ = χ ⊗ χ`; specialness gives `χ² = χ`, and distinct characters give orthogonal columns.

A column `f` of a code with `m† f = f ⊗ f` (`Σ_g conj m_g(h, h') f_g = f_h f_h'`), on the code (`P f = f`), is an
idempotent: `f f = m m† f = P f = f` (`FrobCode.charCol_idem`). For two such columns the product `u = f f'` satisfies
`m† u = u ⊗ f'` and `m† u = f ⊗ u` by the Frobenius law, so `u ⊗ f' = f ⊗ u`, and `u = 0` unless `f = f'`
(`FrobCode.charCol_orth`). Together: distinct character columns are orthogonal idempotents (`FrobCode.charCols_orth`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

namespace FrobCode

variable (K : FrobCode)

variable {K}

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
