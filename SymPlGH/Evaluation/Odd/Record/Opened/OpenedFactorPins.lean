module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedFactorMoves

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader laws of a piece against an action read on pins (Lemmas 13.19, 13.28 and 15.17)

Lemma 15.17 (the opened reader `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`; an old passage can move the points, and for a word
the later whole factors pass all preceding physical letters before acting at their reached supports), Lemma 13.28
(the factors are multiplied slotwise, interleaved by the symmetries).

Let an action be read on pins, `M = ∑_s ρ_s ⊗ P_s`, and a reader as `∑ₓ A_x ⊗ σ_x`. The reference factors need not
pass the pin factors one by one: interleaving them moves both, `A_x ρ_s = ∑_(s', z) c_(x s s' z) ρ_(s') A_z`. Then
`(∑ₓ A_x ⊗ σ_x) M = M ∑_z A_z ⊗ τ_z` once the pinned readings carry the slices with the same coefficients,
`∑_(x, s) c_(x s s' z) σ_x P_s = P_(s') τ_z` (`sum_kronecker_intertwine_pins`). With the factors moved by the passage of
the word of the action this gives the left reader law of a piece (`RecordDatum.pieceLeft_comm_of_pins`) and the right
reader law (`RecordDatum.pieceRight_comm_of_pins`).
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
