module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRightPinLawSum
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceSummedLaw
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPinReaders
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadersLive
public import SymPlGH.Evaluation.Odd.Record.PinDataOfLine
public import SymPlGH.Util.PremisesClose
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The left reader laws of the pieces from the factor pins at the slot pieces and the pinned data at the genuine
dual pieces (Section 15)

See Section 15.

A live piece is a reader slot piece or a genuine dual piece (`RNatCell.piece_cases_of_reading`). At the slot pieces
the left reader law follows from the summed law at the pins of the factors
(`RecordDatum.pieceLeft_comm_of_factorPins_sum`, the data `BentCellPremises.FactorPinsLeftSlots`), at the genuine dual
pieces from the pinned data carried by a line
(`RecordDatum.pieceLeft_comm_of_pins_rev_w`, the data `BentCellPremises.PinDataLeftMates`); together they give the
commutation with the whole turned left actions (`BentCellPremises.wholeReadersLeft_of_slotsMates`,
`rnatBentWholeReadersLeft_of_slotsMates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs Kronecker

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

section Bent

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
  Notation.baseW Notation.rdW

variable {cell Np R' X E}

open scoped Notation.tyK Notation.κc Notation.MLk_MRk Notation.Pck Notation.WTR_WTL Notation.vW

open Lean Meta Elab Term in
/-- `argOf% h k`: the `k`-th argument, counted from the last, of the type of `h` as it stands. -/
local elab "argOf% " h:term:max k:num : term => do
  let e ← elabTerm h none
  let ty ← instantiateMVars (← inferType e)
  let args := ty.getAppArgs
  let n := k.getNat
  if n == 0 || args.size < n then throwErrorAt h "argOf%: no such argument"
  return args[args.size - n]!

open Lean Meta Elab Term in
/-- `pinRefl% h`: the reflexivity of the cut reader `Pc` that the type `PinDataLeft laws Pc W` of `h` carries, read off
from that type as it stands. -/
local elab "pinRefl% " h:term:max : term => do
  let e ← elabTerm h none
  let ty ← instantiateMVars (← inferType e)
  let args := ty.getAppArgs
  if args.size < 2 then throwErrorAt h "pinRefl%: not a statement about a cut reader"
  mkEqRefl args[args.size - 2]!

end RNatCell

end Bent

/-! ### The three parts at the cell's own codes -/

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC
  Notation.PremC_2

end SymPlGH.Evaluation.Odd.Record
