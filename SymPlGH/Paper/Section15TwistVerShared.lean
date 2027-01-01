module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings

/-!
# The shared data of the verification moved by a slot permutation (Section 15)

A slot permutation `g` carries a cut `e'` to the cut `α_g e'`. The shared data of the verification
at `e'` give shared data at `α_g e'`: the pieces, their spin spaces, parities and block spinors are
kept, the reader of each piece is conjugated by `α_g` (the slot twist `otwist`), and the reader slot
of each piece over a letter with readers is moved by the action of `g` on the readers of its letter.
The conjugated reader is the reader at the moved slot (`otwist_readerOfSlot_move`), so the moved data are
again shared data.

* `RecordDatum.slotMoveAt`, `RecordDatum.slotPieceMove`: the move of a reader slot, and of a slot
  piece, by a slot permutation; the inverse permutation undoes it.
* `VerShared.slotTwist`: the shared data moved by `g`.
* `VerShared.slotTwist_inv_slotTwist`, `VerShared.slotTwist_one`: moving by `g` and then by `g⁻¹`
  gives the data back, and the identity moves nothing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- **The move of a reader slot of a letter by a slot permutation**: a slot carrying a reader goes to
the slot of the moved reader; the one slot of a letter without readers stays. -/
def slotMoveAt (g : R.Perms) (a : Fin R.letters) (t : Fin (max 1 (R.readerCount a))) :
    Fin (max 1 (R.readerCount a)) :=
  if h : t.val < R.readerCount a then R.slotOfOption a (some (R.readerAct g a ⟨t.val, h⟩)) else t

variable (R) in
/-- **The move of a slot piece by a slot permutation**: the letter is kept, the reader slot moved. -/
def slotPieceMove (g : R.Perms) (s : R.SlotPiece) : R.SlotPiece := ⟨s.1, R.slotMoveAt g s.1 s.2⟩

theorem slotMoveAt_val_of_lt (g : R.Perms) (a : Fin R.letters) (t : Fin (max 1 (R.readerCount a)))
    (h : t.val < R.readerCount a) : (R.slotMoveAt g a t).val = (R.readerAct g a ⟨t.val, h⟩).val := by
  unfold slotMoveAt
  rw [dif_pos h]
  rfl

/-- **The inverse permutation undoes the move of a reader slot.** -/
theorem slotMoveAt_inv_apply (g : R.Perms) (a : Fin R.letters) (t : Fin (max 1 (R.readerCount a))) :
    R.slotMoveAt g⁻¹ a (R.slotMoveAt g a t) = t := by
  by_cases h : t.val < R.readerCount a
  · have h' : (R.slotMoveAt g a t).val < R.readerCount a := by
      rw [slotMoveAt_val_of_lt g a t h]
      exact (R.readerAct g a ⟨t.val, h⟩).isLt
    apply Fin.ext
    rw [slotMoveAt_val_of_lt g⁻¹ a _ h']
    have e : (⟨(R.slotMoveAt g a t).val, h'⟩ : Fin (R.readerCount a)) = R.readerAct g a ⟨t.val, h⟩ :=
      Fin.ext (slotMoveAt_val_of_lt g a t h)
    rw [e, readerAct_inv_apply]
  · have e : R.slotMoveAt g a t = t := by
      unfold slotMoveAt
      rw [dif_neg h]
    rw [e]
    unfold slotMoveAt
    rw [dif_neg h]

/-- **The identity moves no reader slot.** -/
theorem slotMoveAt_one (a : Fin R.letters) (t : Fin (max 1 (R.readerCount a))) : R.slotMoveAt 1 a t = t := by
  by_cases h : t.val < R.readerCount a
  · exact Fin.ext ((slotMoveAt_val_of_lt 1 a t h).trans (by rw [readerAct_one]))
  · unfold slotMoveAt
    rw [dif_neg h]

theorem slotPieceMove_inv_apply (g : R.Perms) (s : R.SlotPiece) :
    R.slotPieceMove g⁻¹ (R.slotPieceMove g s) = s := by
  obtain ⟨a, t⟩ := s
  unfold slotPieceMove
  dsimp only
  rw [slotMoveAt_inv_apply]

/-- **The move of slot pieces is injective.** -/
theorem slotPieceMove_injective (g : R.Perms) : Function.Injective (R.slotPieceMove g) :=
  Function.LeftInverse.injective (g := R.slotPieceMove g⁻¹) (slotPieceMove_inv_apply g)

variable (laws : R.Laws)

/-- **The slot twist of the reader at a slot piece is the reader at the moved slot piece.** -/
theorem otwist_readerOfSlot_move (g : R.Perms) (s : R.SlotPiece) :
    otwist laws g (readerOfSlot laws s) = readerOfSlot laws (R.slotPieceMove g s) := by
  obtain ⟨b, t⟩ := s
  by_cases h : t.val < R.readerCount b
  · have h' : (R.slotMoveAt g b t).val < R.readerCount b := by
      rw [slotMoveAt_val_of_lt g b t h]
      exact (R.readerAct g b ⟨t.val, h⟩).isLt
    show otwist laws g (readerOfSlot laws ⟨b, t⟩) = readerOfSlot laws ⟨b, R.slotMoveAt g b t⟩
    unfold readerOfSlot
    rw [dif_pos h, dif_pos h', otwist_oreader]
    congr 2
    exact Fin.ext (slotMoveAt_val_of_lt g b t h).symm
  · have e : R.slotMoveAt g b t = t := by
      unfold slotMoveAt
      rw [dif_neg h]
    show otwist laws g (readerOfSlot laws ⟨b, t⟩) = readerOfSlot laws ⟨b, R.slotMoveAt g b t⟩
    rw [e]
    unfold readerOfSlot
    simp only [dif_neg h]
    exact otwist_oid laws g _

theorem leftLinear_readerOfSlot (s : R.SlotPiece) : R.LeftLinear (readerOfSlot laws s) :=
  R.leftLinear_readerOfSlotMate laws (Sum.inl s)

end RecordDatum

namespace VerShared

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The shared data moved by a slot permutation `g`**: the shared data at the cut `α_g e'` from those
at `e'`. The pieces, spin spaces, parities and block spinors are kept; the reader of each piece is its
conjugate by `α_g`, and its reader slot is moved by `g`. -/
def slotTwist (S : VerShared R laws) (g : R.Perms) : VerShared R laws where
  pieces := S.pieces
  base := S.base
  spin := S.spin
  spin_pos := S.spin_pos
  parity := S.parity
  reader := fun p => otwist laws g (S.reader p)
  slotOf := fun p => R.slotMoveAt g (S.base p) (S.slotOf p)
  slot_injective := fun p p' h hp =>
    S.slot_injective p p' (R.slotPieceMove_injective g (a₁ := ⟨S.base p, S.slotOf p⟩)
      (a₂ := ⟨S.base p', S.slotOf p'⟩) h) hp
  reader_slotOf := fun p => by
    rw [S.reader_slotOf p]
    exact otwist_readerOfSlot_move laws g ⟨S.base p, S.slotOf p⟩
  blockCount := S.blockCount
  blockSites := S.blockSites
  blockCoeff := S.blockCoeff

variable (S : VerShared R laws) (g : R.Perms)

@[simp] theorem slotTwist_pieces : (S.slotTwist g).pieces = S.pieces := rfl
@[simp] theorem slotTwist_base : (S.slotTwist g).base = S.base := rfl
@[simp] theorem slotTwist_spin : (S.slotTwist g).spin = S.spin := rfl
@[simp] theorem slotTwist_parity : (S.slotTwist g).parity = S.parity := rfl
@[simp] theorem slotTwist_blockCount : (S.slotTwist g).blockCount = S.blockCount := rfl
@[simp] theorem slotTwist_blockSites : (S.slotTwist g).blockSites = S.blockSites := rfl
@[simp] theorem slotTwist_blockCoeff : (S.slotTwist g).blockCoeff = S.blockCoeff := rfl

/-- The reader of a piece of the moved data is the conjugate by `α_g` of its reader. -/
theorem slotTwist_reader (p : Fin S.pieces) : (S.slotTwist g).reader p = otwist laws g (S.reader p) := rfl

/-- The reader slot of a piece of the moved data is its reader slot moved by `g`. -/
theorem slotTwist_slotOf (p : Fin S.pieces) :
    (S.slotTwist g).slotOf p = R.slotMoveAt g (S.base p) (S.slotOf p) := rfl

/-- The reader of a piece of the moved data is the reader of its letter at the moved slot. -/
theorem slotTwist_reader_eq (p : Fin S.pieces) :
    (S.slotTwist g).reader p = R.readerOfSlot laws (R.slotPieceMove g ⟨S.base p, S.slotOf p⟩) :=
  (S.slotTwist g).reader_slotOf p

/-- The readers of shared data are left linear. -/
theorem leftLinear_reader (p : Fin S.pieces) : R.LeftLinear (S.reader p) := by
  rw [S.reader_slotOf p]
  exact R.leftLinear_readerOfSlot laws _

theorem ext_of_eq {S T : VerShared R laws} (hp : S.pieces = T.pieces) (hb : HEq S.base T.base)
    (hs : HEq S.spin T.spin) (hpar : HEq S.parity T.parity) (hr : HEq S.reader T.reader)
    (ho : HEq S.slotOf T.slotOf) (hc : S.blockCount = T.blockCount) (hbs : HEq S.blockSites T.blockSites)
    (hbc : HEq S.blockCoeff T.blockCoeff) : S = T := by
  cases S
  cases T
  cases hp
  cases hb
  cases hs
  cases hpar
  cases hr
  cases ho
  cases hc
  cases hbs
  cases hbc
  rfl

/-- **Moving by `g` and then by `g⁻¹` gives the shared data back.** -/
theorem slotTwist_inv_slotTwist : (S.slotTwist g).slotTwist g⁻¹ = S := by
  refine ext_of_eq rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_) rfl HEq.rfl HEq.rfl
  · funext p
    exact otwist_inv_otwist laws g (S.leftLinear_reader p)
  · funext p
    exact slotMoveAt_inv_apply g (S.base p) (S.slotOf p)

/-- **The identity moves no shared data.** -/
theorem slotTwist_one : S.slotTwist 1 = S := by
  refine ext_of_eq rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_) rfl HEq.rfl HEq.rfl
  · funext p
    exact otwist_one laws (S.leftLinear_reader p)
  · funext p
    exact slotMoveAt_one (S.base p) (S.slotOf p)

end VerShared

end SymPlGH.Evaluation.Odd.Record
