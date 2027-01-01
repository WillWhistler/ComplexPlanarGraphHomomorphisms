module

public import SymPlGH.Problem.Checkerboard.CheckerboardTerminalOwnerTape
public import SymPlGH.Problem.NormLedgerRoots

/-!
# Read the two terminal coefficients on the preserved assignment
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {Kind G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {a w d b k : ℕ}
  (kindBits : BitEncoding Kind)

local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)
local notation "TagBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "Coefficient" => optionBitEncoding (scalarLedgerBits G k)
local notation "Tape" => TerminalOwnerLedgerTape Kind a w
local notation "TapeBits" => terminalOwnerLedgerTapeBits kindBits a w
local notation "Assignment" => List (Fin d)
local notation "AssignmentBits" => listBitEncoding (finBitEncoding d)
local notation "Input" => prodBitEncoding (TapeBits) (AssignmentBits)

abbrev CheckerboardTerminalLedgerEntry.Addresses := prodBitEncoding natBitEncoding natBitEncoding
open CheckerboardTerminalLedgerEntry
local notation "Bindings" => listBitEncoding (ledgerBindingBits w a kindBits)
local notation "Head" => prodBitEncoding (Bindings) Addresses

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

attribute [local irreducible] addressedLedgerTapeProgram assignLedgerTapeProgram

set_option maxRecDepth 2600 in
/-- Two character reductions on a single evaluation of the original instruction tape. -/
def terminalOwnerPhysicalRootPairProgram (C : ℕ) (fallback : Fin d) (left right : Fin b → Option E) :
    Program (Tape × Assignment) (Option E × Option E) (Input) (prodBitEncoding (Coefficient) (Coefficient)) := by
  let source := (projectFirst (Head) nativeOccurrenceChartBits).comp (projectFirst (TapeBits) (AssignmentBits))
  let bindings := (projectFirst (Bindings) Addresses).comp source
  let addresses := (projectSecond (Bindings) Addresses).comp source
  let assigned := (assignLedgerTapeProgram kindBits fallback).comp
    ((projectSecond (TapeBits) (AssignmentBits)).fanout bindings)
  let values := (addressedLedgerTapeProgram (TagBits) localRead C).comp assigned
  let cells := listBitEncoding (CellBits)
  let indices := projectFirst Addresses cells
  let past := projectSecond Addresses cells
  let select (position : Program (ℕ × ℕ) ℕ Addresses natBitEncoding) (root : Fin b → Option E) :=
    (ledgerRootProgram root).comp ((selectFramedListGetD (CellBits) (Fin.last b,1)).comp
      ((position.comp indices).fanout past))
  exact ((select (projectFirst natBitEncoding natBitEncoding) left).fanout
    (select (projectSecond natBitEncoding natBitEncoding) right)).comp (addresses.fanout values)

attribute [local irreducible] terminalOwnerPhysicalRootPairProgram nativeLedgerLogicalEntryProgram

end SymPlGH.Record
