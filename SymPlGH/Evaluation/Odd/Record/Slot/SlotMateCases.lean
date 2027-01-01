module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderSlots
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces

/-!
# Every piece is the piece of a reader slot or a genuine dual piece (Section 15)

Lemma 15.17 and Section 15 (one genuine dual piece for each reader slot).

When every letter has a reader slot, every slot piece lies at a reader slot (`slotPiece_lt`), so every piece is the
piece of a reader slot or the genuine dual piece of one (`RecordDatum.smPiece_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Every piece is the piece of a reader slot or a genuine dual piece**, when every letter has readers. -/
theorem smPiece_cases (hpos : ∀ c, 0 < R.readerCount c) (a : Fin R.slotMatePieces) :
    (∃ b j, a = R.smPieceAt b (some j)) ∨ ∃ b j, a = R.smMateAt b j := by
  obtain ⟨x, rfl⟩ := R.slotMateEquiv.surjective a
  rcases x with ⟨b, k⟩ | ⟨b, j⟩
  · refine Or.inl ⟨b, ⟨k.val, R.slotPiece_lt ⟨b, k⟩ (hpos b)⟩, ?_⟩
    unfold smPieceAt
    congr 2
  · exact Or.inr ⟨b, j, rfl⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
