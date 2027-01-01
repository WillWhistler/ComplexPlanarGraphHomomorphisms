module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotShared

/-!
# The readers of distinct slot pieces over one letter are orthogonal

See Lemma 15.17.

The reader of a letter at a slot piece is the reader of the letter at that slot, or the identity on a letter without
readers. A letter without readers has a single slot piece, and the readers of a letter at distinct slots are
orthogonal, so the readers of distinct slot pieces over one letter are orthogonal (`RecordDatum.readerOfSlot_orth`).
In particular the slot readers of the wire datum are orthogonal over each letter
(`RecordDatum.wireSlotReader_orth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The readers of distinct slot pieces over one letter are orthogonal.** -/
theorem readerOfSlot_orth (laws : R.Laws) (s s' : R.SlotPiece) (hb : s'.1 = s.1) (hne : s ≠ s') :
    ocomp laws (readerOfSlot laws s)
      (ocast R (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb) (readerOfSlot laws s')) = 0 := by
  obtain ⟨a, i⟩ := s
  obtain ⟨a', i'⟩ := s'
  dsimp only at hb
  have hb' : a = a' := hb.symm
  subst hb'
  have hii : i ≠ i' := fun h => hne (by rw [h])
  have hpos : 0 < R.readerCount a := by
    rcases Nat.eq_zero_or_pos (R.readerCount a) with h0 | h0
    · exfalso
      apply hii
      have h1 : max 1 (R.readerCount a) = 1 := by rw [h0]; rfl
      apply Fin.ext
      have hi : i.val < 1 := lt_of_lt_of_eq i.isLt h1
      have hi' : i'.val < 1 := lt_of_lt_of_eq i'.isLt h1
      omega
    · exact h0
  have hmax : max 1 (R.readerCount a) = R.readerCount a := max_eq_right hpos
  have hi : i.val < R.readerCount a := lt_of_lt_of_eq i.isLt hmax
  have hi' : i'.val < R.readerCount a := lt_of_lt_of_eq i'.isLt hmax
  show ocomp laws (readerOfSlot laws ⟨a, i⟩) (readerOfSlot laws ⟨a, i'⟩) = 0
  unfold readerOfSlot
  rw [dite_eq_left hi, dite_eq_left hi', oreader_mul, ite_eq_right]
  intro h
  exact hii (Fin.ext (congrArg Fin.val h :))

variable (W : R.WireLetters) (laws' : (R.adjoinWire W).Laws)

/-- **The slot readers of the wire datum are orthogonal over each letter** (Lemma 15.17). -/
theorem wireSlotReader_orth (a a' : Fin R.slotPieces) (hb : wemb (R.slotPieceBase a') = wemb (R.slotPieceBase a))
    (hne : a ≠ a') :
    ocomp laws' (wireSlotReader W laws' a)
      (ocast (R.adjoinWire W) (congrArg (fun x => [x]) hb) (congrArg (fun x => [x]) hb)
        (wireSlotReader W laws' a')) = 0 :=
  readerOfSlot_orth laws' (wembSlot W (R.slotPieceEquiv.symm a)) (wembSlot W (R.slotPieceEquiv.symm a')) hb
    fun h => hne (R.slotPieceEquiv.symm.injective (wembSlot_injective W h))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
