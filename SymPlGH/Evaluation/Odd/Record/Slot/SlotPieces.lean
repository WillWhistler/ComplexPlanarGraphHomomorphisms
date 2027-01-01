module

public import SymPlGH.Evaluation.Odd.Record.VerificationInstance

/-!
# The pieces of a record datum at the reader slots of its letters

Lemma 15.17 (the reader `Θ_i` of a point is the orthogonal projection onto the selected
piece; the pieces of a letter are its reader points).

The pieces over a letter with readers are its reader slots; a letter without readers carries one piece
(`RecordDatum.SlotPiece`, numbered by `slotPieceEquiv`). The piece of a letter at a reader slot is `slotPieceAt`, the
first piece of the letter when no slot is given; over a letter with readers the slots are a bijection onto the
pieces over it (`slotPieceAt_bijective`). The reader of a piece is the reader of its letter at its slot, and the
identity on a letter without readers (`slotPieceReader`, `slotPieceReader_pieceAt`). These are the fields `pieces`, `base`,
`base_onto`, `pieceAt`, `base_pieceAt`, `pieceAt_bijective`, `reader`, `reader_left`, `reader_pieceAt` of a
verification input over the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The number of slot pieces. -/
def slotPieces : ℕ := Fintype.card R.SlotPiece

/-- The slot pieces numbered. -/
def slotPieceEquiv : R.SlotPiece ≃ Fin R.slotPieces := Fintype.equivFin _

/-- The letter of a piece. -/
def slotPieceBase (p : Fin R.slotPieces) : Fin R.letters := (R.slotPieceEquiv.symm p).1

/-- The reader count of a letter is at most `max 1` of it. -/
theorem readerCount_le_max (a : Fin R.letters) : R.readerCount a ≤ max 1 (R.readerCount a) := le_max_right _ _

/-- `max 1` of the reader count is positive. -/
theorem max_readerCount_pos (a : Fin R.letters) : 0 < max 1 (R.readerCount a) :=
  Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- The slot of a letter at a reader slot, the first slot when none is given. -/
def slotOfOption (a : Fin R.letters) : Option (Fin (R.readerCount a)) → Fin (max 1 (R.readerCount a))
  | some i => Fin.castLE (R.readerCount_le_max a) i
  | none => ⟨0, R.max_readerCount_pos a⟩

/-- **The piece of a letter at a reader slot** (Lemma 15.17). -/
def slotPieceAt (a : Fin R.letters) (i : Option (Fin (R.readerCount a))) : Fin R.slotPieces :=
  R.slotPieceEquiv ⟨a, R.slotOfOption a i⟩

/-- The base of the slot piece at a slot of `a` is `a`. -/
theorem slotPieceBase_pieceAt (a : Fin R.letters) (i : Option (Fin (R.readerCount a))) :
    R.slotPieceBase (R.slotPieceAt a i) = a := by
  simp [slotPieceBase, slotPieceAt]

/-- Every letter is the base of some slot piece. -/
theorem slotPieceBase_onto (a : Fin R.letters) : ∃ p, R.slotPieceBase p = a :=
  ⟨R.slotPieceAt a none, R.slotPieceBase_pieceAt a none⟩

/-- **Over a letter with readers the reader slots are the pieces** (Lemma 15.17). -/
theorem slotPieceAt_bijective (a : Fin R.letters) (ha : 0 < R.readerCount a) :
    Function.Bijective fun i : Fin (R.readerCount a) =>
      (⟨R.slotPieceAt a (some i), R.slotPieceBase_pieceAt a (some i)⟩ : {p : Fin R.slotPieces // R.slotPieceBase p = a}) := by
  refine ⟨fun i j hij => ?_, fun q => ?_⟩
  · have h := R.slotPieceEquiv.injective (congrArg Subtype.val hij)
    rw [Sigma.mk.inj_iff] at h
    have h2 : (R.slotOfOption a (some i)).val = (R.slotOfOption a (some j)).val := congrArg Fin.val (eq_of_heq h.2)
    exact Fin.ext h2
  · obtain ⟨p, hp⟩ := q
    obtain ⟨⟨b, s⟩, rfl⟩ := R.slotPieceEquiv.surjective p
    have hb : b = a := by simpa [slotPieceBase] using hp
    subst hb
    have hs : s.val < R.readerCount b := s.isLt.trans_le (max_eq_right (Nat.succ_le_of_lt ha)).le
    refine ⟨⟨s.val, hs⟩, Subtype.ext ?_⟩
    change R.slotPieceEquiv ⟨b, Fin.castLE (R.readerCount_le_max b) ⟨s.val, hs⟩⟩ = R.slotPieceEquiv ⟨b, s⟩
    rfl

variable {R}

variable (R)

/-- **The reader of a piece** (Lemma 15.17): the reader of its letter at its slot. -/
def slotPieceReader (laws : R.Laws) (p : Fin R.slotPieces) : R.OMap [R.slotPieceBase p] [R.slotPieceBase p] :=
  readerOfSlot laws (R.slotPieceEquiv.symm p)

/-- The reader of every slot piece is left linear. -/
theorem leftLinear_slotPieceReader (laws : R.Laws) (p : Fin R.slotPieces) : R.LeftLinear (R.slotPieceReader laws p) := by
  unfold slotPieceReader readerOfSlot
  split_ifs
  · exact R.leftLinear_leftExtend laws _
  · exact R.leftLinear_oid laws _

/-- The readers of equal slots agree up to transport. -/
theorem readerOfSlot_congr (laws : R.Laws) {s t : R.SlotPiece} (h : t = s) :
    readerOfSlot laws t = ocast R (congrArg (fun x : R.SlotPiece => [x.1]) h).symm
      (congrArg (fun x : R.SlotPiece => [x.1]) h).symm (readerOfSlot laws s) := by
  subst h
  rfl

/-- **The reader of the piece at a reader slot is the reader at the slot** (Lemma 15.17). -/
theorem slotPieceReader_pieceAt (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.slotPieceReader laws (R.slotPieceAt a (some i)) =
      ocast R (congrArg (fun x => [x]) (R.slotPieceBase_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (R.slotPieceBase_pieceAt a (some i))).symm (oreader laws a i) := by
  have h : R.slotPieceEquiv.symm (R.slotPieceAt a (some i)) = ⟨a, R.slotOfOption a (some i)⟩ :=
    R.slotPieceEquiv.symm_apply_apply _
  have hr : readerOfSlot laws (⟨a, R.slotOfOption a (some i)⟩ : R.SlotPiece) = oreader laws a i :=
    dite_eq_left (show (R.slotOfOption a (some i)).val < R.readerCount a from i.isLt)
  unfold slotPieceReader
  rw [R.readerOfSlot_congr laws h, hr]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
