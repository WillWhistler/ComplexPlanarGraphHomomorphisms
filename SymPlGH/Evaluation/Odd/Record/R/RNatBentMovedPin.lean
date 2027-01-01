module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceVacuum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceAtomOps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRootMovedPin
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAgreeLeft
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostTurnRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnPinRead
public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Chains.PtReadTurn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassRangeRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.PinSliceCut
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Evaluation.Odd.Record.Cut.CutZPinsComm
public import SymPlGH.Evaluation.Odd.Codes.ChartCutPassageOn
public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinProducts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScale
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The residue of the pieces at the members at their vacua, transported-column form (Lemma 15.17)

Lemma 15.17 (the subscript follows the copy).

`RNatBentMemberLandCoreAt`: at every member `e` of a family `At` of central cuts and live piece, a transport `π` of
the points of the centre with the slices and the column at `π h'` agreeing on the pin blocks of the live pins at the
vacuum `vSel` of the piece (`RNatCell.RootPinsAgreeAt`, the per-pin input in agreement form). The
factor `A` of the piece is `1` or `Ū` read on the letter (`RNatCell.CellBentData.cellPieceA_pieceAt`); at `t = t₀` the
agreement on the copied head pin block is `RNatCell.headPin_agree_letter`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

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
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

section Piece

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

open scoped SymPlGH.Evaluation.Odd.Record.Notation.Ib

/-- **The factor of the piece of a letter at a reader slot on the dual wire letter**
(Lemmas 15.16 and 15.17): `1` on the
first fused letter, the unitary `Ū` of the grade of `l(R, 1)` read on the letter on the second, at the normalised
source of the cell. -/
theorem CellBentData.cellPieceA_pieceAt (I : CellBentData Y Np R' X E) (hUL : I.UL = cellSrcUL Y X)
    (b : Fin 2) (j : Option (Fin ((Ib).datum.readerCount b))) :
    I.cellPieceA ((Ib).datum.smPieceAt b j) =
      if b = 0 then 1 else Matrix.of fun a a' : WordIdx (X.bendWireDatum E false).letterDim
          [(RecordDatum.wireDual (R := X.fusedDatum E) : Fin (X.bendWireDatum E false).letters)] =>
        rightHeadSrc (D := D) (period := period) a.1 a'.1 := by
  have hb : (Ib).datum.smBase ((Ib).datum.smPieceAt b j) = b := (Ib).datum.smBase_pieceAt b j
  unfold CellBentData.cellPieceA
  rw [hb, hUL]
  match b with
  | 0 => rfl
  | 1 => exact wirePieceA_one_eq_srcMat Y X E _ (rightHeadGrade_val (period := period))

end RNatCell

end Piece

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.KWC Notation.FIC Notation.hFC Notation.HostC
  Notation.vSC Notation.σC

end SymPlGH.Evaluation.Odd.Record
