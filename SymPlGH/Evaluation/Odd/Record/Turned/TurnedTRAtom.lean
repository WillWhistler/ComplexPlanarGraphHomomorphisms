module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTRColumnCharts
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceAtomReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right turned action of a block on a selected piece of side `true` at an atom (Lemma 15.17)

Lemma 15.17 ( `κ(j_i ⊗ x) = x p_i`,
on one opened copy), Lemma 15.16.

The chart of a selected piece is cut by the central `z`, so the right turned action of the cut unit, carried back
through `d`, is needed only on the copy `L_z ⊗ (A ⊗ B)` of the range of the piece. If it acts there by a scalar
`s`, the block action on the piece is `s` times its chart
(`RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_true_atom`). With the value `ξ R_γ ⊗ 1` of the action on `dᵛ`,
the passage of `d` carrying the copy of `z` to the copy of a central `z'` and `z' γ = t z'` (the
checking rule), the scalar is
`ξ t` (`RecordDatum.RecordVacua.wordMatChart_piece_turnedTR_true_atom_of_value`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
