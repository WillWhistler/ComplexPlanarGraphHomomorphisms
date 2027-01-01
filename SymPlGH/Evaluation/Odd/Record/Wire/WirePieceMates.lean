module

public import SymPlGH.Evaluation.Odd.Record.MateConjugate
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedReadings
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

/-!
# The genuine dual pieces cut at a central element are the mates of the slot pieces (Section 15)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.18 (the genuine dual reader is the
mate of the reader), Lemma 15.17.

At the wire datum the reader of the genuine dual piece of a reader slot is the mate of the reader of the piece of the
slot (`RecordDatum.heq_mateLetter_wireSmReader`). For fused letters reading the pieces on pair words and an exact
pairing of the pair word of the piece of a slot with that of its genuine dual piece by the cup and the cap of the letter
of the piece carried by the readings, the genuine dual piece cut at a central element passing the embedded letters is
the mate of the piece of the slot cut there (`RecordDatum.RecordVacua.FusedLetters.wordRd_cut_mate`): the mate of
`φ† Θ φ` is `φ'† Θ^∨ φ'`, and the mate of the cut reader is the cut mate reader, the cut passing the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}

/-- **The embedded letter of the genuine dual piece of a slot is the dual of that of the piece of the slot.** -/
theorem adjoinWire_dual_smBase_pieceAt (b : Fin R.letters) (j : Fin (R.readerCount b)) :
    (R.adjoinWire W).dual ((wemb ∘ R.smBase) (R.smPieceAt b (some j))) = (wemb ∘ R.smBase) (R.smMateAt b j) := by
  show (R.adjoinWire W).dual (wemb (R.smBase (R.smPieceAt b (some j)))) = wemb (R.smBase (R.smMateAt b j))
  rw [R.smBase_pieceAt, R.smBase_mateAt]
  rfl

/-- **At the wire datum the reader of the genuine dual piece of a slot is the mate of the reader of the piece of the
slot** (Section 15). -/
theorem heq_mateLetter_wireSmReader (laws : R.Laws) (hW : W.Laws) (b : Fin R.letters) (j : Fin (R.readerCount b)) :
    HEq (mateLetter (adjoinWire_laws laws hW) ((wemb ∘ R.smBase) (R.smPieceAt b (some j)))
      (wireSmReader W laws (R.smPieceAt b (some j)))) (wireSmReader W laws (R.smMateAt b j)) := by
  have key : ∀ (x y : Fin R.letters) (hx : x = b) (hy : y = R.dual b),
      HEq (mateLetter (adjoinWire_laws laws hW) (wemb x) (adjoinWireMap W [x] [x]
          (ocast R (congrArg (fun x => [x]) hx).symm (congrArg (fun x => [x]) hx).symm (oreader laws b j))))
        (adjoinWireMap W [y] [y] (ocast R (congrArg (fun x => [x]) hy).symm (congrArg (fun x => [x]) hy).symm
          (mateLetter laws b (oreader laws b j)))) := by
    intro x y hx hy
    subst hx hy
    rw [← adjoinWire_map_mateLetter laws hW]
    rfl
  unfold wireSmReader
  rw [R.smReader_pieceAt laws, R.smReader_mateAt laws]
  exact key _ _ (R.smBase_pieceAt b (some j)) (R.smBase_mateAt b j)

namespace RecordVacua.FusedLetters

variable {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)} (F : X.FusedLetters)
  (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.ZW Notation.PckW

/-- **The genuine dual piece of a slot cut at a central element is the mate of the piece of the slot cut there**
(Section 15): for a central element `c₀` passing the embedded letters and an exact pairing of the pair word of the piece
of a reader slot with that of its genuine dual piece by the cup and the cap of the letter of the piece carried by the
readings of the two pieces, the cut genuine dual piece is the mate of the cut piece. -/
theorem wordRd_cut_mate
    (hfl : ∀ a, F.fl (baseW a) = [(R.adjoinWire W).dual d, d] ∨ F.fl (baseW a) = [d, (R.adjoinWire W).dual d])
    {c₀ : R.Reg → L.K} (hc₀ : (R.adjoinWire W).LetterCentralOn lawsW (Set.range wemb) c₀) (b : Fin R.letters)
    (j : Fin (R.readerCount b)) (P : ExactPairing (ZW (R.smPieceAt b (some j))) (ZW (R.smMateAt b j)))
    (hη : P.coevaluation' = wordRd lawsW (ocast (R.adjoinWire W) rfl
        (congrArg (fun x => [baseW (R.smPieceAt b (some j)), x]) (adjoinWire_dual_smBase_pieceAt b j))
        (ocup lawsW (baseW (R.smPieceAt b (some j))))) ≫
      (wordRd lawsW (F.pieceφ d hfl (R.smPieceAt b (some j))) ⊗ₘ wordRd lawsW (F.pieceφ d hfl (R.smMateAt b j))))
    (hε : P.evaluation' = (wordRd lawsW (oadj lawsW (F.pieceφ d hfl (R.smMateAt b j))) ⊗ₘ
        wordRd lawsW (oadj lawsW (F.pieceφ d hfl (R.smPieceAt b (some j))))) ≫
      wordRd lawsW (ocast (R.adjoinWire W)
        (congrArg (fun x => [x, baseW (R.smPieceAt b (some j))]) (adjoinWire_dual_smBase_pieceAt b j)) rfl
        (ocap lawsW (baseW (R.smPieceAt b (some j)))))) :
    letI : HasRightDual (ZW (R.smPieceAt b (some j))) := ⟨ZW (R.smMateAt b j)⟩
    (PckW (R.smMateAt b j)) = (PckW (R.smPieceAt b (some j)))ᘁ := by
  have hrd := obimod_wireSmReader laws hW (R.smPieceAt b (some j))
  have h := wordRd_mate_conj lawsW (adjoinWire_dual_smBase_pieceAt b j) (obimod_pieceφ hfl _) (obimod_pieceφ hfl _)
    (pieceφ_iso hfl _) (pieceφ_iso hfl _) P hη hε (obimod_ocut hc₀.1 hrd)
  rw [h]
  congr 2
  have hu : ∀ x ∈ [(R.adjoinWire W).dual (baseW (R.smPieceAt b (some j)))], x ∈ Set.range wemb := by
    intro x hx
    rw [List.mem_singleton] at hx
    exact ⟨R.dual (R.smBase (R.smPieceAt b (some j))), hx.symm⟩
  rw [mateLetter_ocut hc₀.1 hrd, ← ocut_eq_rcut_of_letterCentralOn hc₀ hu _ (obimod_mateLetter hrd), ocast_ocut_comm]
  rw [eq_of_heq ((heq_ocast _ _ _).trans (heq_mateLetter_wireSmReader laws hW b j))]

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
