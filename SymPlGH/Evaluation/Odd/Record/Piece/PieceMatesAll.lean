module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceMateSelf
public import SymPlGH.Evaluation.Odd.Record.LetterConjPairing
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

/-!
# Every piece is the adjoint of the mate of a piece on the same side (Section 15)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17.

For fused letters with self-dual embedded letters and nested pairings of the pair words whose coevaluation is the cup
of a letter carried by its readings (`hpair`), every piece that is the piece of a reader slot or a genuine dual piece
(`hcases`) is the adjoint of the mate of the other piece of its slot, read on the same side: the genuine dual piece is
the mate of the slot piece, and the slot piece the mate of the genuine dual piece, the mate of the mate reader being the
reader (`hmm`) (`exists_mateAdjoint_piece`). The evaluation of the pairing is that of the pairing of the letter
carried along the readings (`exists_letterConjPairing`), equal to it by its coevaluation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}

namespace RecordVacua.FusedLetters

variable {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)} (F : X.FusedLetters)
  (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.Zs

/-- The transported chart of a slot piece is a coisometry. -/
theorem ocast_φ_coiso (a : Fin R.slotMatePieces) {Z : List (Fin (R.adjoinWire W).letters)} (h : F.fl (baseW a) = Z) :
    ocomp lawsW (ocast (R.adjoinWire W) rfl h (F.φ (baseW a)))
      (oadj lawsW (ocast (R.adjoinWire W) rfl h (F.φ (baseW a)))) = oid lawsW Z := by
  subst h
  exact F.φ_coiso (baseW a)

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
