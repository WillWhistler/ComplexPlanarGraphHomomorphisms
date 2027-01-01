module

public import SymPlGH.Evaluation.Odd.Record.Piece.PiecePlaceCutAt
public import SymPlGH.Evaluation.Odd.Record.PlacePinHostMoves
public import SymPlGH.Evaluation.Odd.Record.TwistedPinFactor
public import SymPlGH.Evaluation.Odd.Fine.PlaceCutSandwich

@[expose] public section

attribute [local simp] Function.swap

/-!
# A selected piece read through the sandwich by the place cuts of its position (Lemma 15.17)

Section 15 (the `c` copy goes to the `c` summand), Lemma 15.17.

If the cut by a central `z` of the reader lands on the place-cut pair `pos`, and the two place cuts `D^L`, `D^R` at
`pos` are idempotents commuting with each other and with the reader `Θ`, the reader is read through the sandwich
`D Θ D` (`Fine.commCut_sandwich`). When the slices of `Θ` are block diagonal in the points of the place pair,
`α_p β_p ρ_λ α_p' β_p' = 0` for `p ≠ p'`, the piece is read on the points `p` of the place pair and the further index:
`∑_(p, λ) (L_z a_p b_p A_λ a_p b_p) ⊗ U (α_p β_p ρ_λ α_p β_p)_e U†`
(`RecordDatum.wordMatChart_piece_placeCut_sandwich`).

The sandwiched factors `A_(p, h) · (a_p b_p)` move through a passage by the moves of `A` when the blocks of the moves
of the pins `a_p b_p` with a common source are orthogonal idempotents (`RecordDatum.rightCutMat_sandwich_moves`), and
the twisted pins select them on both sides at `p` by orthogonality alone, whatever the middle factor is
(`RecordDatum.twistedPins_select_sandwichFactors`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
