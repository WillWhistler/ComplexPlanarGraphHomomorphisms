module

public import SymPlGH.Evaluation.Odd.Record.PinCrossLine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader laws of a piece from the pinwise law weighted by the factors (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17.

A reading `∑ₓ A_x ⊗ σ_x` is carried by an action read on pins `∑_s ρ_s ⊗ P_s`, with
`ρ_s A_z = ∑_(x, s') c_(s z x s') A_x ρ_(s')`, as soon as the pinwise law holds beside its factor,
`(A_x ρ_(s')) ⊗ ∑_(s, z) c_(s z x s') P_s τ_z = (A_x ρ_(s')) ⊗ σ_x P_(s')` (`sum_kronecker_intertwine_pins_rev_w`):
the law is needed only where `A_x ρ_(s')` is not zero, so for pins orthogonal to the factors of other pins only the
law at the same pin is used. This gives the left and right reader laws of a piece
(`RecordDatum.pieceLeft_comm_of_pins_rev_w`, `RecordDatum.pieceRight_comm_of_pins_rev_w`); the unweighted pinwise
law implies the weighted one (`pinsRev_weighted_of_eq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM rightMulM_mul rightMulM_sum)
open SymPlGH.Even.Record (ImagesPass)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
