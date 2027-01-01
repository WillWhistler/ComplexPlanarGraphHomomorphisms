module

public import SymPlGH.Evaluation.Odd.Record.Piece.PiecePositionsAt
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceMates
public import SymPlGH.Evaluation.Odd.Record.MatePieceBlocks
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

/-!
# The genuine dual pieces at a transported member (Lemmas 15.17 and 15.18)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17 (pieces carry member to
member), Lemma 15.17.

A member need not pass the letters; it is carried by each reader to another member (Lemma 15.17, per reader): the right
cut by `c₁` of the mate of the reader of the piece of a slot is the left cut by `c₀`. Then the genuine dual
piece cut at `c₀` is the mate of the piece of the slot cut at `c₁`
(`RecordDatum.RecordVacua.FusedLetters.wordRd_cut_mate_of_transport`), and it obeys the position law at `c₀` wherever
the piece of its slot does at `c₁`, the two sides exchanged
(`RecordDatum.RecordVacua.FusedLetters.posLawWith_mate_of_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A genuine dual piece is dead at a transported member where the piece of its slot is**
(Section 15): for central `c₁`, `c₀` with `c₁` carried to `c₀` by the mate of the reader of the piece of the slot, the
cut reader of the genuine dual piece at `c₀` is the mate of the cut reader of the slot at `c₁`. -/
theorem ocut_wireSmReader_mateAt_eq_zero_of_transport {W : R.WireLetters} (laws : R.Laws) (hW : W.Laws)
    {c₀ c₁ : R.Reg → L.K} (hc₀ : (R.adjoinWire W).IsCentral c₀) (hc₁ : (R.adjoinWire W).IsCentral c₁)
    (b : Fin R.letters) (j : Fin (R.readerCount b))
    (htr : ocut (R.adjoinWire W) c₀ (mateLetter (adjoinWire_laws laws hW) _
        (wireSmReader W laws (R.smPieceAt b (some j)))) =
      rcut (adjoinWire_laws laws hW) c₁ (mateLetter (adjoinWire_laws laws hW) _
        (wireSmReader W laws (R.smPieceAt b (some j)))))
    (h : ocut (R.adjoinWire W) c₁ (wireSmReader W laws (R.smPieceAt b (some j))) = 0) :
    ocut (R.adjoinWire W) c₀ (wireSmReader W laws (R.smMateAt b j)) = 0 := by
  have hrd := obimod_wireSmReader laws hW (R.smPieceAt b (some j))
  have e : ocut (R.adjoinWire W) c₀ (mateLetter (adjoinWire_laws laws hW) _
      (wireSmReader W laws (R.smPieceAt b (some j)))) = 0 := by
    rw [htr, ← mateLetter_ocut hc₁ hrd, h, mateLetter_zero]
  have hh := heq_ocut_of_heq (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j))
    (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j)) (heq_mateLetter_wireSmReader laws hW b j) c₀
  rw [e] at hh
  have hz := heq_ocast (R := R.adjoinWire W) (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j))
    (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j)) (0 : (R.adjoinWire W).OMap _ _)
  rw [ocast_zero] at hz
  exact (eq_of_heq (hz.trans hh)).symm

namespace RecordVacua.FusedLetters

variable {W : R.WireLetters} {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)}
  (F : X.FusedLetters) (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.ZW

set_option hygiene false in
local notation "PckZ" z:max a':max => (wordRd lawsW (oadj lawsW (F.pieceφ d hfl a')) ≫
  wordRd lawsW (ocut (R.adjoinWire W) z (wireSmReader W laws a')) ≫ wordRd lawsW (F.pieceφ d hfl a'))

open scoped Notation.PW

/-- **The genuine dual piece cut at a transported member is the mate of the piece of the slot**
(Section 15): for central `c₁`, `c₀` with `c₁` carried to `c₀` by the mate of the reader of the piece of the slot, and
an exact pairing of the two pair words by the carried cup and cap of the letter of the piece, the genuine dual piece cut
at `c₀` is the mate of the piece of the slot cut at `c₁`. -/
theorem wordRd_cut_mate_of_transport
    (hfl : ∀ a, F.fl (baseW a) = [(R.adjoinWire W).dual d, d] ∨ F.fl (baseW a) = [d, (R.adjoinWire W).dual d])
    {c₀ c₁ : R.Reg → L.K} (hc₀ : (R.adjoinWire W).IsCentral c₀) (hc₁ : (R.adjoinWire W).IsCentral c₁)
    (b : Fin R.letters) (j : Fin (R.readerCount b))
    (htr : ocut (R.adjoinWire W) c₀ (mateLetter lawsW _ (wireSmReader W laws (R.smPieceAt b (some j)))) =
      rcut lawsW c₁ (mateLetter lawsW _ (wireSmReader W laws (R.smPieceAt b (some j)))))
    (P : ExactPairing (ZW (R.smPieceAt b (some j))) (ZW (R.smMateAt b j)))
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
    (PckZ c₀ (R.smMateAt b j)) = (PckZ c₁ (R.smPieceAt b (some j)))ᘁ := by
  have hrd := obimod_wireSmReader laws hW (R.smPieceAt b (some j))
  have h := wordRd_mate_conj lawsW (adjoinWire_dual_smBase_pieceAt b j) (obimod_pieceφ hfl _) (obimod_pieceφ hfl _)
    (pieceφ_iso hfl _) (pieceφ_iso hfl _) P hη hε (obimod_ocut hc₁ hrd)
  rw [h]
  congr 2
  rw [mateLetter_ocut hc₁ hrd, ← htr, ocast_ocut_comm]
  rw [eq_of_heq ((heq_ocast _ _ _).trans (heq_mateLetter_wireSmReader laws hW b j))]

/-- **The genuine dual piece obeys the position law at a transported member wherever the piece of its slot does**
(Section 15): for a self-adjoint central `c₀`, a central `c₁` carried to `c₀` by the mate of
the reader of the piece of the slot, self-adjoint readers, the exact pairing of the two pair words by the carried cup
and cap of the letter of the piece of the slot, and the adjoint mates of the actions of every block on the piece of the
slot being the actions of the same block on the genuine dual piece, the two sides exchanged. -/
theorem posLawWith_mate_of_transport
    (hfl : ∀ a, F.fl (baseW a) = [(R.adjoinWire W).dual d, d] ∨ F.fl (baseW a) = [d, (R.adjoinWire W).dual d])
    {c₀ c₁ : R.Reg → L.K} (hc₀ : (R.adjoinWire W).IsCentral c₀) (hstar : (R.adjoinWire W).star c₀ = c₀)
    (hc₁ : (R.adjoinWire W).IsCentral c₁) (hsa : ∀ a, oadj lawsW (wireSmReader W laws a) = wireSmReader W laws a)
    (v : X.V) (TL TR : ∀ b : Bool, X.ι v → ((PW b) ⟶ (PW b))) (b : Fin R.letters) (j : Fin (R.readerCount b))
    (htr : ocut (R.adjoinWire W) c₀ (mateLetter lawsW _ (wireSmReader W laws (R.smPieceAt b (some j)))) =
      rcut lawsW c₁ (mateLetter lawsW _ (wireSmReader W laws (R.smPieceAt b (some j)))))
    (P : ExactPairing (ZW (R.smPieceAt b (some j))) (ZW (R.smMateAt b j)))
    (hη : P.coevaluation' = wordRd lawsW (ocast (R.adjoinWire W) rfl
        (congrArg (fun x => [baseW (R.smPieceAt b (some j)), x]) (adjoinWire_dual_smBase_pieceAt b j))
        (ocup lawsW (baseW (R.smPieceAt b (some j))))) ≫
      (wordRd lawsW (F.pieceφ d hfl (R.smPieceAt b (some j))) ⊗ₘ wordRd lawsW (F.pieceφ d hfl (R.smMateAt b j))))
    (hε : P.evaluation' = (wordRd lawsW (oadj lawsW (F.pieceφ d hfl (R.smMateAt b j))) ⊗ₘ
        wordRd lawsW (oadj lawsW (F.pieceφ d hfl (R.smPieceAt b (some j))))) ≫
      wordRd lawsW (ocast (R.adjoinWire W)
        (congrArg (fun x => [x, baseW (R.smPieceAt b (some j))]) (adjoinWire_dual_smBase_pieceAt b j)) rfl
        (ocap lawsW (baseW (R.smPieceAt b (some j))))))
    (hmL : ∀ i : X.ι v, TL (F.side d (base := baseW) (R.smMateAt b j)) i =
      letI : HasRightDual (ZW (R.smPieceAt b (some j))) := ⟨ZW (R.smMateAt b j)⟩
      (wordDagger lawsW).adjoint
        ((TR (F.side d (base := baseW) (R.smPieceAt b (some j))) i)ᘁ))
    (hmR : ∀ i : X.ι v, TR (F.side d (base := baseW) (R.smMateAt b j)) i =
      letI : HasRightDual (ZW (R.smPieceAt b (some j))) := ⟨ZW (R.smMateAt b j)⟩
      (wordDagger lawsW).adjoint
        ((TL (F.side d (base := baseW) (R.smPieceAt b (some j))) i)ᘁ))
    (h : PosLawWith (laws := laws) (hW := hW) F d hfl c₁ v TL TR (R.smPieceAt b (some j))) :
    PosLawWith (laws := laws) (hW := hW) F d hfl c₀ v TL TR (R.smMateAt b j) := by
  let _ : HasRightDual (ZW (R.smPieceAt b (some j))) := ⟨ZW (R.smMateAt b j)⟩
  have hP' := wordRd_cut_mate_of_transport (laws := laws) (hW := hW) F d hfl hc₀ hc₁ b j htr P hη hε
  have hsa' := adjoint_wordRd_piece lawsW (obimod_pieceφ hfl (R.smMateAt b j)) hc₀ hstar
    (obimod_wireSmReader laws hW (R.smMateAt b j)) (hsa (R.smMateAt b j))
  obtain ⟨⟨pL, hL⟩, ⟨pR, hR⟩⟩ := h
  exact ⟨⟨pR, fun k => dual_piece_posLaw lawsW hP' hsa' _ _ (Equiv.refl _) hmL pR hR k⟩,
    ⟨pL, fun k => dual_piece_posLaw lawsW hP' hsa' _ _ (Equiv.refl _) hmR pL hL k⟩⟩

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
