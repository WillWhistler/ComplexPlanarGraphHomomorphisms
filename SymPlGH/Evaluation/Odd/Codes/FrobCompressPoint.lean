module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointWitness
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress

@[expose] public section

attribute [local simp] Function.swap

/-!
# A minimal self-adjoint idempotent of a code read in orthonormal coordinates of its range (Sections 13 and 15)

Section 13 (codes on ranges), Lemma 15.17 (the opened code read on the coordinates of
its range), Lemma 15.17.

For an isometry `v` onto the range of the projection of a code `K` (`vᴴ v = 1`, `v vᴴ = P`), the compressed code
(`FrobCode.compress`) has the product `vᴴ m (v ⊗ v)`, the unit `vᴴ η` and the cup `(vᴴ ⊗ vᴴ) m^* η`
(`FrobCode.compress_cup`), so its product of two vectors is `vᴴ (v a · v b)` (`FrobCode.compress_vmul`). A vector `e`
of the range (`P e = e`) that is idempotent, fixed by both stars and minimal (`e · (w · e) ∈ ℂ e`) gives the vector
`vᴴ e` of the compressed code with the same laws and the same counit (`FrobCode.compress_point`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

namespace FrobCode

variable {K : FrobCode} {k : ℕ}

variable (v : Matrix K.H (Fin k) ℂ) (iso : vᴴ * v = 1) (range : v * vᴴ = K.P)

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
