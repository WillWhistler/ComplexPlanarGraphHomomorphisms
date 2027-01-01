module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceOrbit
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceMatePositions
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMateCases
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceMatesAll
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOfPiece
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mates of the pieces of the reader slots (Section 15)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece).

The pair words of the piece of a reader slot and of its genuine dual piece are paired exactly by the cup and the cap
of the letter carried along the readings of the two pieces (`RNatCell.exists_mate_pairing`, from
`RecordDatum.exists_letterConjPairing` and the readings being isometries and coisometries). With the chosen vacua read
through the piece of the slot (`RecordDatum.slotOfPiece`) and the adjoint mates of the fused block actions at every
vacuum for that pairing (`RNatCell.MatePairingAt`), this gives the mates of the pieces
(`RNatCell.pieceMateFacts_of_mirrors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Pieces

open RecordDatum RecordDatum.WholeLifts

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC Notation.YP

include Np in
/-- **The carried pairing of the pair words of a slot piece and of its genuine dual piece** (Section 15): the
coevaluation is the cup of the letter of the slot piece carried by the readings of the two pieces, the evaluation the
cap carried by their adjoints. -/
def MatePairingAt {Cw : WireCell (lawsb)} (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b))
    (Pr : ExactPairing (⟨[fusedX (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))),
      fusedY (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j)))]⟩ : WordCat (lawsb))
      (⟨[fusedX (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)),
      fusedY (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j))]⟩ : WordCat (lawsb))) : Prop :=
  (fun _ : N.Placement =>
    Pr.coevaluation' = wordRd (lawsb) (ocast (Rb) rfl
      (congrArg (fun x => [baseW ((Ib).datum.smPieceAt b (some j)), x]) (adjoinWire_dual_smBase_pieceAt b j))
      (ocup (lawsb) (baseW ((Ib).datum.smPieceAt b (some j))))) ≫
    (wordRd (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smPieceAt b (some j))) ⊗ₘ
      wordRd (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smMateAt b j))) ∧
  Pr.evaluation' = (wordRd (lawsb) (oadj (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smMateAt b j))) ⊗ₘ
      wordRd (lawsb) (oadj (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smPieceAt b (some j))))) ≫
    wordRd (lawsb) (ocast (Rb)
      (congrArg (fun x => [x, baseW ((Ib).datum.smPieceAt b (some j))]) (adjoinWire_dual_smBase_pieceAt b j)) rfl
      (ocap (lawsb) (baseW ((Ib).datum.smPieceAt b (some j)))))) Np

open RecordDatum.RecordVacua.FusedLetters (obimod_pieceφ pieceφ_iso fl_side) in
include Np in
/-- **The exact pairing of the pair words of a slot piece and of its genuine dual piece** (Section 15): by the cup
and the cap of the letter of the slot piece carried along the two readings. -/
theorem exists_mate_pairing (Cw : WireCell (lawsb)) (Fl : Cw.vacua.FusedLetters) (snakeW : (Rb).Snake)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)) :
    ∃ Pr : ExactPairing (⟨[fusedX (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))),
          fusedY (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j)))]⟩ : WordCat (lawsb))
        (⟨[fusedX (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)),
          fusedY (Rb) dW (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j))]⟩ : WordCat (lawsb)),
      Pr.coevaluation' = wordRd (lawsb) (ocast (Rb) rfl
          (congrArg (fun x => [baseW ((Ib).datum.smPieceAt b (some j)), x]) (adjoinWire_dual_smBase_pieceAt b j))
          (ocup (lawsb) (baseW ((Ib).datum.smPieceAt b (some j))))) ≫
        (wordRd (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smPieceAt b (some j))) ⊗ₘ
          wordRd (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smMateAt b j))) ∧
      Pr.evaluation' = (wordRd (lawsb) (oadj (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smMateAt b j))) ⊗ₘ
          wordRd (lawsb) (oadj (lawsb) (Fl.pieceφ dW hfl ((Ib).datum.smPieceAt b (some j))))) ≫
        wordRd (lawsb) (ocast (Rb)
          (congrArg (fun x => [x, baseW ((Ib).datum.smPieceAt b (some j))]) (adjoinWire_dual_smBase_pieceAt b j)) rfl
          (ocap (lawsb) (baseW ((Ib).datum.smPieceAt b (some j))))) :=
  exists_letterConjPairing (lawsb) snakeW (adjoinWire_dual_smBase_pieceAt b j) (obimod_pieceφ hfl _)
    (obimod_pieceφ hfl _) (pieceφ_iso hfl _) (Fl.ocast_φ_coiso (laws := (Ib).laws) (hW := hWb) _ (fl_side hfl _))
    (pieceφ_iso hfl _) (Fl.ocast_φ_coiso (laws := (Ib).laws) (hW := hWb) _ (fl_side hfl _))
end RNatCell

end Pieces

end SymPlGH.Evaluation.Odd.Record
