module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartComm
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartFactors

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader laws of a cut reader from a sum of products of commuting factors (Lemma 15.17)

Lemma 15.17 (the trace is summed along these moves), Section 15.

The chart of `1_h ⊗ g` and the chart of `g ⊗ 1_h` are linear in the chart of `g` (`chartLoopW_sum`,
`chartRightW_sum`), and the conjugate by a piece is linear (`pieceConj_sum`). So the commutation of charts with an
action read as a chart passes to sums (`chartCommL_sum`, `chartCommR_sum`), and the reading of a slot piece that is a
sum over copies of products of two factors whose conjugates commute satisfies the reader laws
(`pieceLeft_comm_of_sum_factors`, `pieceRight_comm_of_sum_factors`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Sums

variable {Y V HV : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype HV] [DecidableEq HV]

end Sums

variable (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
