module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePositions
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceMateFacts
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mates of the pieces of the reader slots for the turned actions of the blocks (Lemma 15.17 and Theorem 15.20)

Theorem 15.20 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17
(the right action of the lifted opposite is the turned left action).

For any block actions `TL`, `TR` on the fused pair words, the mates of the pieces of the reader slots
(`PieceMateFactsAt`) hold for the vacua chosen through the piece of the slot when the adjoint mates of the actions of
every block on the piece of a slot are the actions of the same block on its genuine dual piece, the two sides exchanged
(`RNatCell.ActionMirrors`, `RNatCell.pieceMateFactsAt_of_mirrors`) for the carried pairing of the pair words
(`RNatCell.MatePairingAt`), which exists (`RNatCell.exists_mate_pairing`). At the host of the cell this gives the
mates for the turned actions (`RNatCell.CellBentData.pieceMateFactsAt_turned`) from the mirror laws of the turned
actions (`RNatCell.CellBentData.TurnedMirrors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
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
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC Notation.YP Notation.PWa Notation.PWb

variable {Cw : WireCell (lawsb)}

include Np in
/-- **The mirror laws of block actions** (Theorem 15.20): for the carried pairing of the pair words of a slot piece and
of its genuine dual piece, at every vacuum and block the adjoint mate of the right (left) action of the block on the
slot piece is its left (right) action on the genuine dual piece. -/
def ActionMirrors (Fl : Cw.vacua.FusedLetters)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (TL TR : ∀ (v : Cw.vacua.V) (b : Bool), Cw.vacua.ι v → ((PWb b) ⟶ (PWb b))) : Prop :=
  ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b))
    (Pr : ExactPairing (PWa ((Ib).datum.smPieceAt b (some j))) (PWa ((Ib).datum.smMateAt b j))),
    MatePairingAt Np R' X E Fl hfl b j Pr →
    letI : HasRightDual (PWa ((Ib).datum.smPieceAt b (some j))) := ⟨PWa ((Ib).datum.smMateAt b j)⟩
    (∀ (v : Cw.vacua.V) (i : Cw.vacua.ι v), TL v (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)) i =
      (wordDagger (lawsb)).adjoint ((TR v (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))) i)ᘁ)) ∧
    (∀ (v : Cw.vacua.V) (i : Cw.vacua.ι v), TR v (Fl.side dW (base := baseW) ((Ib).datum.smMateAt b j)) i =
      (wordDagger (lawsb)).adjoint ((TL v (Fl.side dW (base := baseW) ((Ib).datum.smPieceAt b (some j))) i)ᘁ))

set_option maxHeartbeats 1000000

set_option maxHeartbeats 200000

end RNatCell

end Pieces

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib_2 Notation.Wb_2 Notation.hWb_2 Notation.Rb_wW_etc Notation.lawsb_6
  Notation.baseW_PckU Notation.rdW_2 Notation.hflW_2 Notation.AtI_2 Notation.YPa Notation.PWc_2


/-- **The mirror laws of the turned actions of the blocks at the host of the cell** (Lemma 15.17 and Theorem 15.20): for
the carried pairing of the pair words of a slot piece and of its genuine dual piece, the adjoint mate of the right
(left) turned action of a block on the slot piece is its left (right) turned action on the genuine dual piece. -/
def CellBentData.TurnedMirrors (I : CellBentData Y Np R' X E) : Prop :=
  kapp% (@ActionMirrors _ _ _ _ _ _ _ _ _ Np _ _ R' X E) I.cw I.fl
    (fun a : Fin (Ib).datum.slotMatePieces =>
      X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb ((Ib).datum.smBase a)))
    I.turnedTL I.turnedTR

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
