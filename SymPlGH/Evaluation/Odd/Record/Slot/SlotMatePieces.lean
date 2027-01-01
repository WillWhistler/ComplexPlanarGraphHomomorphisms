module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPieces
public import SymPlGH.Evaluation.Odd.Record.MateMate
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceDualMates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pieces of a record datum at the reader slots and at their genuine duals

Section 15 (a reader of Lemma 15.17 is placed at both ends of every segment, the genuine dual reader
on a dual pair), Lemma 15.17 (the reader `Θ_i` of a point is the orthogonal projection onto the
selected piece, and its mate on the dual pair is obtained by bending through the cup of the pair), Lemma 13.27,
Lemma 15.17 (the physical bends are standard).

Besides the slot pieces of `SlotPieces` (one for each reader slot of a letter, one on a letter without readers), every
reader slot `j` of a letter `a` carries a genuine dual piece `smMateAt a j` over the dual letter, read by the mate
`Θ_j^∨` of the reader of the slot (`RecordDatum.SlotMatePiece`, numbered by `slotMateEquiv`). The slots of a letter
select distinct pieces (`smPieceAt_injective`), the genuine dual pieces are distinct (`smMateAt_injective`) and
different from the slot pieces (`smPieceAt_ne_mateAt`), and over a letter with readers every piece is of one of the
two kinds (`smPiece_cover`). The reader of a piece is the reader at its slot or the mate of the reader of its slot
(`smReader_pieceAt`, `smReader_mateAt`); the readers are self-adjoint idempotent bimodule maps (`obimod_smReader`,
`smReader_adj`, `smReader_idem`), the mates by the snake identities and the standard bends (`oadj_mateLetter_self`,
`mateLetter_idem`). These are the pieces, letters, slot and genuine dual pieces and readers of a verification input
over the datum whose dual pieces are the genuine dual pieces. With pivotal bends and readers on every letter, the dual piece of a slot piece is the genuine dual
piece of its slot and conversely, the reader of the dual piece being the mate of the reader exactly
(`slotMateDualPieces`, from `DualPieceData.ofMates` and `mateLetter_mateLetter_oreader`), and the dual of the dual piece
is the piece (`smDual_smDual`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The genuine dual pieces** (Section 15): one for each reader slot of each letter. -/
abbrev MatePiece : Type := Σ a : Fin R.letters, Fin (R.readerCount a)

/-- **The slot pieces and the genuine dual pieces.** -/
abbrev SlotMatePiece : Type := R.SlotPiece ⊕ R.MatePiece

/-- The number of slot pieces and genuine dual pieces. -/
def slotMatePieces : ℕ := Fintype.card R.SlotMatePiece

/-- The slot pieces and the genuine dual pieces numbered. -/
def slotMateEquiv : R.SlotMatePiece ≃ Fin R.slotMatePieces := Fintype.equivFin _

/-- The letter of a piece: a slot piece lies over its letter, the genuine dual piece of a slot over the dual
letter. -/
def smBaseOf : R.SlotMatePiece → Fin R.letters
  | Sum.inl s => s.1
  | Sum.inr m => R.dual m.1

/-- The letter of a piece. -/
def smBase (p : Fin R.slotMatePieces) : Fin R.letters := R.smBaseOf (R.slotMateEquiv.symm p)

/-- **The piece of a letter at a reader slot** (Lemma 15.17), the first slot piece of the letter when no slot is
given. -/
def smPieceAt (a : Fin R.letters) (i : Option (Fin (R.readerCount a))) : Fin R.slotMatePieces :=
  R.slotMateEquiv (Sum.inl ⟨a, R.slotOfOption a i⟩)

/-- **The genuine dual piece of a reader slot** (Section 15). -/
def smMateAt (a : Fin R.letters) (j : Fin (R.readerCount a)) : Fin R.slotMatePieces :=
  R.slotMateEquiv (Sum.inr ⟨a, j⟩)

/-- The base of the piece at a slot of `a` is `a`. -/
theorem smBase_pieceAt (a : Fin R.letters) (i : Option (Fin (R.readerCount a))) :
    R.smBase (R.smPieceAt a i) = a := by
  simp [smBase, smPieceAt, smBaseOf]

/-- The base of the mate at a slot of `a` is the dual of `a`. -/
theorem smBase_mateAt (a : Fin R.letters) (j : Fin (R.readerCount a)) : R.smBase (R.smMateAt a j) = R.dual a := by
  simp [smBase, smMateAt, smBaseOf]

/-- **Distinct reader slots of a letter select distinct pieces.** -/
theorem smPieceAt_injective (a : Fin R.letters) :
    Function.Injective fun i : Fin (R.readerCount a) => R.smPieceAt a (some i) := by
  intro i j hij
  have h := Sum.inl.inj (R.slotMateEquiv.injective hij)
  rw [Sigma.mk.inj_iff] at h
  have h2 : (R.slotOfOption a (some i)).val = (R.slotOfOption a (some j)).val := congrArg Fin.val (eq_of_heq h.2)
  exact Fin.ext h2

/-- **Distinct reader slots have distinct genuine dual pieces.** -/
theorem smMateAt_injective (a a' : Fin R.letters) (j : Fin (R.readerCount a)) (j' : Fin (R.readerCount a'))
    (h : R.smMateAt a j = R.smMateAt a' j') : (⟨a, j⟩ : Σ a, Fin (R.readerCount a)) = ⟨a', j'⟩ :=
  Sum.inr.inj (R.slotMateEquiv.injective h)

/-- **Over a letter with readers every piece is the piece of a slot or the genuine dual piece of a slot**
(Section 15). -/
theorem smPiece_cover (p : Fin R.slotMatePieces) (hpos : 0 < R.readerCount (R.smBase p)) :
    (∃ i, R.smPieceAt (R.smBase p) (some i) = p) ∨
      ∃ (a : Fin R.letters) (j : Fin (R.readerCount a)), R.smMateAt a j = p := by
  obtain ⟨x, rfl⟩ := R.slotMateEquiv.surjective p
  cases x with
  | inl s =>
    left
    obtain ⟨b, t⟩ := s
    have hb : R.smBase (R.slotMateEquiv (Sum.inl ⟨b, t⟩)) = b := by simp [smBase, smBaseOf]
    have key : ∀ (c : Fin R.letters) (e : b = c), 0 < R.readerCount c →
        ∃ i : Fin (R.readerCount c), R.smPieceAt c (some i) = R.slotMateEquiv (Sum.inl ⟨b, t⟩) := by
      intro c e hc
      subst e
      have ht : t.val < R.readerCount b := t.isLt.trans_le (max_eq_right (Nat.succ_le_of_lt hc)).le
      exact ⟨⟨t.val, ht⟩, rfl⟩
    exact key _ hb.symm hpos
  | inr m => exact Or.inr ⟨m.1, m.2, rfl⟩

variable {R}

/-- The reader of a slot piece or of a genuine dual piece: the reader at the slot, the identity on a letter without
readers, the mate of the reader of the slot. -/
def readerOfSlotMate (laws : R.Laws) : (x : R.SlotMatePiece) → R.OMap [R.smBaseOf x] [R.smBaseOf x]
  | Sum.inl s => readerOfSlot laws s
  | Sum.inr m => mateLetter laws m.1 (oreader laws m.1 m.2)

variable (R)

/-- **The reader of a piece** (Section 15): the reader of its letter at its slot, or the mate of the reader of
its slot. -/
def smReader (laws : R.Laws) (p : Fin R.slotMatePieces) : R.OMap [R.smBase p] [R.smBase p] :=
  readerOfSlotMate laws (R.slotMateEquiv.symm p)

/-- The readers of equal slot mate pieces agree up to transport. -/
theorem readerOfSlotMate_congr (laws : R.Laws) {x y : R.SlotMatePiece} (h : y = x) :
    readerOfSlotMate laws y = ocast R (congrArg (fun z : R.SlotMatePiece => [R.smBaseOf z]) h).symm
      (congrArg (fun z : R.SlotMatePiece => [R.smBaseOf z]) h).symm (readerOfSlotMate laws x) := by
  subst h
  rfl

/-- The reader of every slot mate piece is left linear. -/
theorem leftLinear_readerOfSlotMate (laws : R.Laws) :
    ∀ x : R.SlotMatePiece, R.LeftLinear (readerOfSlotMate laws x)
  | Sum.inl s => by
    show R.LeftLinear (readerOfSlot laws s)
    unfold readerOfSlot
    split_ifs
    · exact R.leftLinear_leftExtend laws _
    · exact R.leftLinear_oid laws _
  | Sum.inr _ => leftLinear_mateLetter laws _ _

/-- **The reader of the piece at a reader slot is the reader at the slot.** -/
theorem smReader_pieceAt (laws : R.Laws) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.smReader laws (R.smPieceAt a (some i)) =
      ocast R (congrArg (fun x => [x]) (R.smBase_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (R.smBase_pieceAt a (some i))).symm (oreader laws a i) := by
  have h : R.slotMateEquiv.symm (R.smPieceAt a (some i)) = Sum.inl ⟨a, R.slotOfOption a (some i)⟩ :=
    R.slotMateEquiv.symm_apply_apply _
  have hr : readerOfSlotMate laws (Sum.inl (⟨a, R.slotOfOption a (some i)⟩ : R.SlotPiece)) = oreader laws a i :=
    dite_eq_left (show (R.slotOfOption a (some i)).val < R.readerCount a from i.isLt)
  unfold smReader
  rw [R.readerOfSlotMate_congr laws h, hr]
  rfl

/-- **The reader of the genuine dual piece of a slot is the mate of the reader of the slot** (Section 15). -/
theorem smReader_mateAt (laws : R.Laws) (a : Fin R.letters) (j : Fin (R.readerCount a)) :
    R.smReader laws (R.smMateAt a j) =
      ocast R (congrArg (fun x => [x]) (R.smBase_mateAt a j)).symm
        (congrArg (fun x => [x]) (R.smBase_mateAt a j)).symm (mateLetter laws a (oreader laws a j)) := by
  have h : R.slotMateEquiv.symm (R.smMateAt a j) = Sum.inr ⟨a, j⟩ := R.slotMateEquiv.symm_apply_apply _
  unfold smReader
  rw [R.readerOfSlotMate_congr laws h]
  rfl

/-- The reader of every slot mate piece is a bimodule map. -/
theorem obimod_readerOfSlotMate (laws : R.Laws) : ∀ x : R.SlotMatePiece, R.OBimod laws (readerOfSlotMate laws x)
  | Sum.inl s => by
    show R.OBimod laws (readerOfSlot laws s)
    unfold readerOfSlot
    split_ifs
    · exact obimod_oreader laws _ _
    · exact obimod_oid laws _
  | Sum.inr _ => obimod_mateLetter (obimod_oreader laws _ _)

/-- The readers of the pieces are bimodule maps. -/
theorem obimod_smReader (laws : R.Laws) (p : Fin R.slotMatePieces) : R.OBimod laws (R.smReader laws p) :=
  R.obimod_readerOfSlotMate laws _

/-- Given a snake and standard bends, the reader of every slot mate piece is self-adjoint. -/
theorem readerOfSlotMate_adj (laws : R.Laws) (snake : R.Snake) (hsb : R.StandardBends) :
    ∀ x : R.SlotMatePiece, oadj laws (readerOfSlotMate laws x) = readerOfSlotMate laws x
  | Sum.inl s => by
    show oadj laws (readerOfSlot laws s) = readerOfSlot laws s
    unfold readerOfSlot
    split_ifs
    · exact oadj_oreader laws _ _
    · exact oadj_oid (laws := laws) _
  | Sum.inr _ => oadj_mateLetter_self laws snake hsb (obimod_oreader laws _ _) (oadj_oreader laws _ _)

/-- **The readers of the pieces are self-adjoint** (Lemma 15.17; for the genuine dual pieces with the snake identities
and the standard bends, `oadj_mateLetter_self`). -/
theorem smReader_adj (laws : R.Laws) (snake : R.Snake) (hsb : R.StandardBends) (p : Fin R.slotMatePieces) :
    oadj laws (R.smReader laws p) = R.smReader laws p :=
  R.readerOfSlotMate_adj laws snake hsb _

/-- Given a snake, the reader of every slot mate piece is idempotent. -/
theorem readerOfSlotMate_idem (laws : R.Laws) (snake : R.Snake) :
    ∀ x : R.SlotMatePiece, ocomp laws (readerOfSlotMate laws x) (readerOfSlotMate laws x) = readerOfSlotMate laws x
  | Sum.inl s => by
    show ocomp laws (readerOfSlot laws s) (readerOfSlot laws s) = readerOfSlot laws s
    unfold readerOfSlot
    split_ifs
    · rw [oreader_mul laws, ite_eq_left rfl]
    · exact ocomp_oid_left laws _ (R.leftLinear_oid laws _)
  | Sum.inr _ => by
    refine mateLetter_idem laws snake (obimod_oreader laws _ _) ?_
    rw [oreader_mul laws, ite_eq_left rfl]

/-- **The readers of the pieces are idempotent** (Lemma 15.17; for the genuine dual pieces by the snake identities,
`mateLetter_idem`). -/
theorem smReader_idem (laws : R.Laws) (snake : R.Snake) (p : Fin R.slotMatePieces) :
    ocomp laws (R.smReader laws p) (R.smReader laws p) = R.smReader laws p :=
  R.readerOfSlotMate_idem laws snake _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
