module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotShared
public import SymPlGH.Evaluation.Odd.Record.AvailableRoot

/-!
# The slot pieces among the slot pieces and the genuine dual pieces at the wire datum

Theorem 15.20 (a reader at both ends of every segment, the genuine dual reader on a dual pair),
Lemma 15.17 (the reader of a point is the orthogonal projection onto the selected piece),
Lemmas 15.16 and 15.17.

The slot pieces of a datum sit among its slot pieces and genuine dual pieces (`RecordDatum.smSlotPiece`), over the same
letters (`smBase_smSlotPiece`), and at the wire datum the readers of the family restricted to the slot pieces are the
readers of the slot pieces (`heq_wireSmReader_smSlotPiece`). The readers of the family are idempotent and, with the
snake identities and standard bends, self-adjoint at the wire datum (`wireSmReader_idem`, `wireSmReader_adj`). An
embedded letter is not a wire letter (`RecordDatum.not_wire_wemb`), and the reference of a complex record datum with a
minimal available projection is not empty (`ComplexRecordData.rdim_pos_of_minimalAvailableProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}

variable (R) in
/-- **A slot piece among the slot pieces and the genuine dual pieces.** -/
def smSlotPiece (p : Fin R.slotPieces) : Fin R.slotMatePieces :=
  R.slotMateEquiv (Sum.inl (R.slotPieceEquiv.symm p))

/-- The base letter of a slot piece seen as a slot mate piece is its base letter. -/
theorem smBase_smSlotPiece (p : Fin R.slotPieces) : R.smBase (R.smSlotPiece p) = R.slotPieceBase p := by
  unfold smBase smSlotPiece
  rw [Equiv.symm_apply_apply]
  rfl

/-- The letters of the slot pieces among the family are their letters, embedded. -/
theorem wemb_smBase_smSlotPiece :
    (fun p => (wemb ∘ R.smBase) (R.smSlotPiece p)) = (wemb ∘ R.slotPieceBase : Fin R.slotPieces → _) :=
  funext fun p => congrArg wemb (smBase_smSlotPiece p)

/-- The reader of a slot mate piece coming from a slot piece is the reader of the slot piece. -/
theorem heq_map_readerOfSlotMate (laws : R.Laws) {x : R.SlotMatePiece} {s : R.SlotPiece} (h : x = Sum.inl s) :
    HEq (adjoinWireMap W [R.smBaseOf x] [R.smBaseOf x] (readerOfSlotMate laws x))
      (adjoinWireMap W [s.1] [s.1] (R.readerOfSlot laws s)) := by
  subst h
  rfl

/-- **The readers of the family at the slot pieces are the readers of the slot pieces** at the wire datum. -/
theorem heq_wireSmReader_smSlotPiece (laws : R.Laws) (hW : W.Laws) :
    HEq (fun p => wireSmReader W laws (R.smSlotPiece p)) (wireSlotReader W (adjoinWire_laws laws hW)) := by
  have key : ∀ p, HEq (wireSmReader W laws (R.smSlotPiece p)) (wireSlotReader W (adjoinWire_laws laws hW) p) :=
    fun p => (heq_map_readerOfSlotMate laws (R.slotMateEquiv.symm_apply_apply _)).trans
      (heq_of_eq (adjoinWire_map_slotPieceReader laws hW p))
  exact Function.hfunext rfl fun p p' hp => (eq_of_heq hp) ▸ key p

/-- **The readers of the family are idempotent** at the wire datum. -/
theorem wireSmReader_idem (laws : R.Laws) (hW : W.Laws) (snake : R.Snake) (p : Fin R.slotMatePieces) :
    ocomp (adjoinWire_laws laws hW) (wireSmReader W laws p) (wireSmReader W laws p) = wireSmReader W laws p := by
  have h := congrArg (adjoinWireMap W [R.smBase p] [R.smBase p]) (R.smReader_idem laws snake p)
  rw [adjoinWire_map_ocomp laws hW] at h
  exact h

/-- **The readers of the family are self-adjoint** at the wire datum, with the snake identities and standard bends. -/
theorem wireSmReader_adj (laws : R.Laws) (hW : W.Laws) (snake : R.Snake) (hsb : R.StandardBends)
    (p : Fin R.slotMatePieces) :
    oadj (adjoinWire_laws laws hW) (wireSmReader W laws p) = wireSmReader W laws p := by
  have h := adjoinWire_map_oadj (W := W) laws hW (R.smReader laws p)
  rw [R.smReader_adj laws snake hsb p] at h
  exact h.symm

/-- **An embedded letter is not a wire letter.** -/
theorem not_wire_wemb (b : Fin R.letters) :
    ¬ (wemb b = wire (R := R) ∨ wemb b = wireDual (R := R)) := by
  rintro (h | h)
  · exact Fin.succ_ne_zero _ h
  · exact Fin.succ_ne_zero _ (Fin.succ_injective _ h)

end RecordDatum

/-- **The reference of a datum with a minimal available projection is not empty**: the projection is nonzero. -/
theorem ComplexRecordData.rdim_pos_of_minimalAvailableProj {C : ComplexRecordData} {Act : (Fin C.rdim → ℂ) → Prop}
    {h : Fin C.rdim → ℂ} (hav : ComplexRecordData.MinimalAvailableProj Act h) : 0 < C.rdim :=
  Nat.pos_of_ne_zero fun h0 => hav.2.1 (funext fun i => absurd i.isLt (by omega))

end SymPlGH.Evaluation.Odd.Record
