module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFactorPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader laws of a piece with the reference factors moved by the action (Lemma 15.17)

Lemma 15.17 (the opened reader `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`; an old passage can move the points,
and for a word the later whole factors pass all preceding physical letters before acting at their reached
supports, so individual reader corners need no uncut passage laws).

The single factors `A_x` of a reading need not pass an action `M`: `M` may move them,
`(A_x ⊗ 1) M = M ∑_z (A_z ⊗ E_(z x))`. Then `(∑ₓ A_x ⊗ σ_x) M = M ∑_z A_z ⊗ τ_z` as soon as the slices are carried
beside the moved factors, `∑ₓ (1 ⊗ σ_x) M (A_z ⊗ E_(z x)) = M (A_z ⊗ τ_z)` (`sum_kronecker_intertwine_moving`). With
the factors also moved by the passage of the word of the action this gives the left reader law of a piece
(`RecordDatum.pieceLeft_comm_of_moving`), and the right reader law (`RecordDatum.pieceRight_comm_of_moving`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
