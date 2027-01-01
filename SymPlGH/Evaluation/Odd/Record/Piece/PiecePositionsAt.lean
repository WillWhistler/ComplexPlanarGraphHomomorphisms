module

public import SymPlGH.Evaluation.Odd.Record.DualPiecePositions
public import SymPlGH.Evaluation.Odd.Record.MatePieceBlocks
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

/-!
# The position laws of the pieces for given block actions on the pair words (Section 15)

Lemma 15.17 (every selected piece has its own pair `(i, j)`), Lemma 15.23 (the genuine dual piece of a slot is the mate
of its piece).

For families `TL`, `TR` of left and right actions of the blocks of a vacuum on the fused pair words of the two sides,
a piece obeys the position law at the vacuum when one block fixes it through `TL` and the others kill it, and likewise
through `TR` (`RecordDatum.RecordVacua.FusedLetters.PosLawWith`). When the adjoint mate of the right (left) action of
every block on the piece of a slot is the left (right) action of the same block on its genuine dual piece, the genuine
dual piece obeys the position law wherever the piece of its slot does, the two sides exchanged
(`RecordDatum.RecordVacua.FusedLetters.posLawWith_mateAt`). The form of the actions is not used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace RecordVacua.FusedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable {W : R.WireLetters} {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)}
  (F : X.FusedLetters) (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.ZW Notation.PckW Notation.PW

open Classical in
/-- **The position law of a piece at a vacuum for given block actions** (Lemma 15.17): the left action `TL` of one
block on the pair word of the side of the piece fixes the piece cut at `c₀` and those of the others kill it, and
likewise for the right actions `TR`. -/
def PosLawWith
    (hfl : ∀ a, F.fl (baseW a) = [(R.adjoinWire W).dual d, d] ∨ F.fl (baseW a) = [d, (R.adjoinWire W).dual d])
    (c₀ : R.Reg → L.K) (v : X.V) (TL TR : ∀ b : Bool, X.ι v → ((PW b) ⟶ (PW b))) (a : Fin R.slotMatePieces) :
    Prop :=
  (∃ pv : X.ι v, ∀ k : X.ι v,
    PckW a ≫ TL (F.side d (base := baseW) a) k = if k = pv then PckW a else 0) ∧
  ∃ pv : X.ι v, ∀ k : X.ι v,
    PckW a ≫ TR (F.side d (base := baseW) a) k = if k = pv then PckW a else 0

/-- **The genuine dual piece obeys the position law wherever the piece of its slot does** (Section 15):
for a self-adjoint central `c₀` passing the embedded letters, self-adjoint readers, the exact pairing of the two pair
words by the carried cup and cap of the letter of the piece of the slot, and the adjoint mates of the actions of every
block on the piece of the slot being the actions of the same block on the genuine dual piece, the two sides
exchanged. -/
theorem posLawWith_mateAt
    (hfl : ∀ a, F.fl (baseW a) = [(R.adjoinWire W).dual d, d] ∨ F.fl (baseW a) = [d, (R.adjoinWire W).dual d])
    {c₀ : R.Reg → L.K} (hc₀ : (R.adjoinWire W).LetterCentralOn lawsW (Set.range wemb) c₀)
    (hstar : (R.adjoinWire W).star c₀ = c₀) (hsa : ∀ a, oadj lawsW (wireSmReader W laws a) = wireSmReader W laws a)
    (v : X.V) (TL TR : ∀ b : Bool, X.ι v → ((PW b) ⟶ (PW b))) (b : Fin R.letters) (j : Fin (R.readerCount b))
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
    (h : PosLawWith (laws := laws) (hW := hW) F d hfl c₀ v TL TR (R.smPieceAt b (some j))) :
    PosLawWith (laws := laws) (hW := hW) F d hfl c₀ v TL TR (R.smMateAt b j) := by
  let _ : HasRightDual (ZW (R.smPieceAt b (some j))) := ⟨ZW (R.smMateAt b j)⟩
  have hP' := wordRd_cut_mate (laws := laws) (hW := hW) F d hfl hc₀ b j P hη hε
  have hsa' := adjoint_wordRd_piece lawsW (obimod_pieceφ hfl (R.smMateAt b j)) hc₀.1 hstar
    (obimod_wireSmReader laws hW (R.smMateAt b j)) (hsa (R.smMateAt b j))
  obtain ⟨⟨pL, hL⟩, ⟨pR, hR⟩⟩ := h
  exact ⟨⟨pR, fun k => dual_piece_posLaw lawsW hP' hsa' _ _ (Equiv.refl _) hmL pR hR k⟩,
    ⟨pL, fun k => dual_piece_posLaw lawsW hP' hsa' _ _ (Equiv.refl _) hmR pL hL k⟩⟩

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
