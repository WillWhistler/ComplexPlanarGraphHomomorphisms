module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutReaderMates
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermRead

/-!
# The slot pieces and the genuine dual pieces at the wire datum

Lemmas 15.17 and 15.23 (a reader of a piece is placed at both ends of every segment, the dual reader on a dual
pair, its mate on the dual pair being obtained by bending through the cup of the pair; the wire letter and its dual
adjoined in front of the old letters; the reader at the dual of a slot).

The mate of a map on an old letter is carried to the mate on the embedded letter (`adjoinWire_map_mateLetter`). The
slot pieces and the genuine dual pieces of a datum (`SlotMatePieces`) sit over the embedded letters of the datum with
the wire letters, read by the readers of the datum carried there (`RecordDatum.wireSmReader`). With the snake
identities, standard and pivotal bends and readers on every letter, the dual piece of a piece (`smDualPiece`: the
genuine dual piece of a slot, the slot of a genuine dual piece) lies over the dual letter and is read by the mate of
the reader, exactly (`smReader_smDualPiece`, and at the wire datum `wireSmReader_smDualPiece`). So the readers cut by
a central element passing the embedded letters have cut readers of dual pieces as mates at every cut
(`exists_mate_cutWireSmReaders`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum.WholeLifts (cutReaders)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}

/-- **The mate of a map on an old letter is carried** to the mate on the embedded letter: the cap, the identity, the
tensor products, the compositions and the cup are carried. -/
theorem adjoinWire_map_mateLetter (laws : R.Laws) (hW : W.Laws) (b : Fin R.letters) (Θ : R.OMap [b] [b]) :
    adjoinWireMap W [R.dual b] [R.dual b] (mateLetter laws b Θ) =
      mateLetter (adjoinWire_laws laws hW) (wemb b) (adjoinWireMap W [b] [b] Θ) := by
  have ht : ∀ {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v'),
      adjoinWireMap W (u ++ u') (v ++ v') (otensor laws f g) =
        ocast (R.adjoinWire W) (List.map_append ..).symm (List.map_append ..).symm
          (otensor (adjoinWire_laws laws hW) (adjoinWireMap W u v f) (adjoinWireMap W u' v' g)) := by
    intro u v u' v' f g
    rw [adjoinWire_map_otensor laws hW]
    exact (heq_iff_eq.mp ((heq_ocast _ _ _).trans (heq_ocast _ _ _))).symm
  unfold mateLetter
  rw [adjoinWire_map_ocast, adjoinWire_map_ocomp laws hW, adjoinWire_map_ocomp laws hW, adjoinWire_map_ocast,
    adjoinWire_map_ocast, ht, ht, ht, ht, adjoinWire_map_oid laws hW,
    adjoinWire_map_ocap W laws hW, adjoinWire_map_ocup W laws hW]
  rfl

variable (W) in
/-- **The readers of the slot pieces and the genuine dual pieces at the wire datum** (Section 15): the
reader of the piece, at its slot or the mate of the reader of its slot, carried to the embedded letter. -/
def wireSmReader (laws : R.Laws) : (R.adjoinWire W).PieceReaders (wemb ∘ R.smBase) := fun p =>
  adjoinWireMap W [R.smBase p] [R.smBase p] (R.smReader laws p)

/-- The wire slot mate reader is a bimodule map. -/
theorem obimod_wireSmReader (laws : R.Laws) (hW : W.Laws) (p : Fin R.slotMatePieces) :
    (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (wireSmReader W laws p) :=
  (obimod_adjoinWire_map_iff laws hW _).mpr (R.obimod_smReader laws p)

variable (R) in
/-- **The dual piece** (Section 15): the genuine dual piece of the piece of a slot, the piece of the slot of a genuine
dual piece. -/
def smDualPiece (hdd : ∀ a, R.dual (R.dual a) = a) : Fin R.slotMatePieces → Fin R.slotMatePieces :=
  dualOfMates R.smBase R.smPieceAt R.smMateAt hdd

/-- The base of the dual slot mate piece is the dual of the base. -/
theorem smBase_smDualPiece (hpos : ∀ a, 0 < R.readerCount a) (hdd : ∀ a, R.dual (R.dual a) = a)
    (p : Fin R.slotMatePieces) : R.smBase (R.smDualPiece hdd p) = R.dual (R.smBase p) :=
  base_dualOfMates R.smBase_pieceAt R.smBase_mateAt R.smPiece_cover hpos hdd p

/-- **The reader of the dual piece is the mate of the reader** (Section 15), exactly: with the snake identities and
standard and pivotal bends the mate of the mate of a reader is the reader (`mateLetter_mateLetter_oreader`). -/
theorem smReader_smDualPiece (laws : R.Laws) (snake : R.Snake) (hsb : R.StandardBends) (hp : R.PivotalBends')
    (hpos : ∀ a, 0 < R.readerCount a) (p : Fin R.slotMatePieces) :
    R.smReader laws (R.smDualPiece hp.1 p) =
      ocast R (congrArg (fun x => [x]) (smBase_smDualPiece hpos hp.1 p)).symm
        (congrArg (fun x => [x]) (smBase_smDualPiece hpos hp.1 p)).symm
        (mateLetter laws (R.smBase p) (R.smReader laws p)) :=
  eq_of_heq ((reader_dualOfMates laws R.smBase_pieceAt R.smBase_mateAt R.smPieceAt_injective R.smPiece_cover hpos
    hp.1 (R.smReader_pieceAt laws) (R.smReader_mateAt laws) (mateLetter_mateLetter_oreader laws snake hsb hp hp.1)
    R.smMateAt_injective p).trans (heq_ocast _ _ _).symm)

/-- The embedded base of the dual piece is the dual of the embedded base. -/
theorem wemb_smBase_smDualPiece (hpos : ∀ a, 0 < R.readerCount a) (hdd : ∀ a, R.dual (R.dual a) = a)
    (p : Fin R.slotMatePieces) :
    (wemb ∘ R.smBase) (R.smDualPiece hdd p) = (R.adjoinWire W).dual ((wemb ∘ R.smBase) p) :=
  congrArg wemb (smBase_smDualPiece hpos hdd p)

/-- **At the wire datum the reader of the dual piece is the mate of the reader** (Section 15), exactly. -/
theorem wireSmReader_smDualPiece (laws : R.Laws) (hW : W.Laws) (snake : R.Snake) (hsb : R.StandardBends)
    (hp : R.PivotalBends') (hpos : ∀ a, 0 < R.readerCount a) (p : Fin R.slotMatePieces) :
    wireSmReader W laws (R.smDualPiece hp.1 p) =
      ocast (R.adjoinWire W) (congrArg (fun x => [x]) (wemb_smBase_smDualPiece (W := W) hpos hp.1 p)).symm
        (congrArg (fun x => [x]) (wemb_smBase_smDualPiece (W := W) hpos hp.1 p)).symm
        (mateLetter (adjoinWire_laws laws hW) ((wemb ∘ R.smBase) p) (wireSmReader W laws p)) := by
  unfold wireSmReader
  rw [smReader_smDualPiece laws snake hsb hp hpos p, adjoinWire_map_ocast, adjoinWire_map_mateLetter laws hW]
  rfl

/-- **The mates of the cut readers of the slot pieces and the genuine dual pieces at the wire datum are cut readers of
dual pieces at every cut** (Section 15): for a central element `c₀` passing the embedded letters, the
dual piece of a piece is read by the mate of the reader, exactly, and the cut passes through the mate. -/
theorem exists_mate_cutWireSmReaders (laws : R.Laws) (hW : W.Laws) (snake : R.Snake) (hsb : R.StandardBends)
    (hp : R.PivotalBends') (hpos : ∀ a, 0 < R.readerCount a) {c₀ : R.Reg → L.K}
    (hc₀ : (R.adjoinWire W).LetterCentralOn (adjoinWire_laws laws hW) (Set.range wemb) c₀)
    (k : R.Reg → L.K) (a : Fin R.slotMatePieces) :
    ∃ (a' : Fin R.slotMatePieces) (hb : (wemb ∘ R.smBase) a' = (R.adjoinWire W).dual ((wemb ∘ R.smBase) a)),
      ocut (R.adjoinWire W) k (cutReaders (R.adjoinWire W) c₀ (wireSmReader W laws) a') =
        ocut (R.adjoinWire W) k (ocast (R.adjoinWire W) (congrArg (fun x => [x]) hb).symm
          (congrArg (fun x => [x]) hb).symm (mateLetter (adjoinWire_laws laws hW) ((wemb ∘ R.smBase) a)
            (cutReaders (R.adjoinWire W) c₀ (wireSmReader W laws) a))) :=
  exists_mate_cutReaders_of_mates hc₀ (obimod_wireSmReader laws hW) (fun a => ⟨R.dual (R.smBase a), rfl⟩)
    (fun a => ⟨R.smDualPiece hp.1 a, wemb_smBase_smDualPiece hpos hp.1 a,
      wireSmReader_smDualPiece laws hW snake hsb hp hpos a⟩) k a

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
