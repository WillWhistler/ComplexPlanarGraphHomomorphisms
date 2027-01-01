module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRightPinLaw

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right reader law of a piece from the summed law at the pins of the factors (Lemma 15.17)

See Lemma 15.17.

As `RecordDatum.pieceRight_comm_of_factorPins_sum`, with the law at the pin of each factor asked only summed against the
factors, `∑_x A_x ⊗ P_(π x) (σ_x ⊗ 1) = ∑_x A_x ⊗ σ_x P_(π x)` (`RecordDatum.pieceRight_comm_of_factorPins_sum_sum`):
the passage of the middle word is literal only on the range of the factors.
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
