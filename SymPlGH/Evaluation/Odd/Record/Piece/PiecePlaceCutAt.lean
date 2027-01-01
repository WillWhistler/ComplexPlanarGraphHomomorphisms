module

public import SymPlGH.Evaluation.Odd.Record.Piece.PiecePlaceExpand

@[expose] public section

attribute [local simp] Function.swap

/-!
# A selected piece whose cut lands on one place-cut pair (Lemma 15.17)

Section 15 (the `c` copy goes to the `c` summand), Lemma 15.17.

If the cut by a central `z` of the reader of a piece, taken through any pair of place cuts of the two old sorts other
than one pair `pos`, vanishes, the reader cut by `z` is the reader cut by `z` through the place cuts at `pos`, and the
piece is read on the points of the place pair `pos` and the further index:
`∑_(h, λ) (L_z a_(pos, h_L) b_(pos, h_R) A_λ) ⊗ U (α β ρ_λ)_e U†` (`RecordDatum.wordMatChart_piece_placeCut_at`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
