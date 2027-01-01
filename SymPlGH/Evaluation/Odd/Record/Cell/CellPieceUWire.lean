module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceUEq
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedPinCutsWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairWordBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceRange
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The matrix of a selected piece read on the pair word of the cell (Section 15)

Lemma 15.17 and Theorem 15.20.

The reading of a selected piece on the pair word of its side is the reading of its fused letter on the wire word,
recast along the pair word of the side (`I.fl.pieceφ`, `wirePieceφ`), so the matrix of the piece is the coordinate
matrix of the reading of the fused letter, renumbered on the pair word of the piece
(`RNatCell.CellBentData.pieceU_eq_wirePieceU`). Read on the pair word `Wᵛ W` of the cell through the identification
of its coordinates with those of the record word (`cellWordEquiv`, `cellAppendEquiv`), it is the matrix `UC` of the
fused letter on the pair word of the cell (`RNatCell.CellBentData.pieceU_cell`), under which the dual pin moves carry
the turned pin cuts back (`RNatCell.turned_cellPinCut_pairMoves_wire`). The cap and the cup of a letter of the bent
datum are those of the datum with the wire (`RNatCell.capLetterM_bendWire`, `RNatCell.cupLetterM_bendWire`).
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

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb_4 Notation.wW Notation.dW
  Notation.baseW_2 Notation.rdW Notation.hflW

local notation "YB" => baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))

open scoped Notation.CBaseY

/-- The pair word of the side of a selected piece is the wire word. -/
theorem CellBentData.pairWord_side_eq (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
      RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)] = [RecordDatum.wireDual, RecordDatum.wire] :=
  (RecordDatum.RecordVacua.FusedLetters.fl_side (F := I.fl) (d := dW) (base := baseW) hflW a).symm.trans
    (X.wireFl_wemb R' E ((Ib).datum.smBase a))

set_option maxHeartbeats 1000000 in
include Np in
/-- **The matrix of a selected piece is the coordinate matrix of the reading of its fused letter on the wire word**
(Lemma 15.17), renumbered on the pair word of the side of the piece: the permutation of the matching of coordinates on
the left shore, the source pair on the right shore. -/
theorem CellBentData.pieceU_eq_wirePieceU (I : CellBentData Y Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    I.pieceU a = (X.wirePieceU R' E I.UL ((Ib).datum.smBase a)).submatrix
      (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (I.pairWord_side_eq a))) id := by
  have e : I.fl.pieceφ dW (base := baseW) hflW a = RecordDatum.ocast (Rb) rfl (I.pairWord_side_eq a).symm
      (X.wirePieceφ R' E (X.adjoinWireDatum_laws E false) I.UL ((Ib).datum.smBase a)) := by
    have e2 : X.wirePieceφ R' E (X.adjoinWireDatum_laws E false) I.UL ((Ib).datum.smBase a) =
        RecordDatum.ocast (Rb) rfl (X.wireFl_wemb R' E ((Ib).datum.smBase a))
          (X.wireφ R' E (X.adjoinWireDatum_laws E false) I.UL (RecordDatum.wemb ((Ib).datum.smBase a))) := by
      kernel_refl
    refine Eq.trans ?_ (congrArg (RecordDatum.ocast (Rb) rfl (I.pairWord_side_eq a).symm) e2).symm
    refine Eq.trans ?_ (RecordDatum.ocast_ocast (R := Rb) rfl (X.wireFl_wemb R' E ((Ib).datum.smBase a)) rfl
      (I.pairWord_side_eq a).symm
      (X.wireφ R' E (X.adjoinWireDatum_laws E false) I.UL (RecordDatum.wemb ((Ib).datum.smBase a)))).symm
    unfold RecordDatum.RecordVacua.FusedLetters.pieceφ
    kernel_refl
  refine I.pieceU_eq_of_unitValC a ?_
  rw [e]
  kernel_exact RecordDatum.unitValC_ocast_one_kron (lawsb) (I.pairWord_side_eq a).symm (I.cellPieceφ a)
    (I.unitValC_cellPieceφ a)

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
