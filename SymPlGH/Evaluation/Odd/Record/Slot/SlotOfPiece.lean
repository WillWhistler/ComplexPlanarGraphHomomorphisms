module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces

/-!
# The piece of the slot of a piece (Section 15)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece).

Every piece has the piece of its slot: a slot piece is its own, the genuine dual piece of a reader slot has the piece
of that slot (`RecordDatum.slotOfPiece`). A choice read through it is the same at a genuine dual piece and at
the piece of its slot (`RecordDatum.ofSlotPiece_mateAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The piece of the slot of a piece**: a slot piece itself, the piece of the reader slot of a genuine dual
piece. -/
def slotOfPiece (a : Fin R.slotMatePieces) : Fin R.slotMatePieces :=
  match R.slotMateEquiv.symm a with
  | Sum.inl _ => a
  | Sum.inr ⟨b, j⟩ => R.smPieceAt b (some j)

/-- The slot piece of the mate at the slot `j` of `b` is the piece at that slot. -/
theorem slotOfPiece_mateAt (b : Fin R.letters) (j : Fin (R.readerCount b)) :
    R.slotOfPiece (R.smMateAt b j) = R.smPieceAt b (some j) := by
  simp [slotOfPiece, smMateAt]

/-- The slot piece of the piece at a slot of `b` is that piece. -/
theorem slotOfPiece_pieceAt (b : Fin R.letters) (i : Option (Fin (R.readerCount b))) :
    R.slotOfPiece (R.smPieceAt b i) = R.smPieceAt b i := by
  simp [slotOfPiece, smPieceAt]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
