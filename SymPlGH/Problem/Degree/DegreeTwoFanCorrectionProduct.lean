module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayDegreeTwo
public import SymPlGH.Complexity.Structured.OptionBindWithRetained
public import SymPlGH.Problem.Terminal.TerminalOldCoefficientProduct
public import SymPlGH.Problem.Degree.DegreeTwoMeasuredEndpointPayments
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoOpenedHost

/-!
# Multiply the corrections of the two issued degree-two fans
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.NativeOwner SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Paid" => BlackBigonStackPaidFan G k
local notation "PaidBits" => blackBigonStackPaidFanBits G k
local notation "Slot" => optionBitEncoding PaidBits
local notation "Result" => optionBitEncoding Ledger

/-- Use each printed fan correction once. A missing paid row
causes the product to fail. -/
def degreeTwoFanCorrectionProductProgram :
    Program (BlackBigonStackFanLedgers G k) (Option E) (blackBigonStackFanLedgersBits G k) Result := by
  let coefficient := (projectSecond (listBitEncoding physicalRootPortBits) Ledger).comp
    (projectSecond blackBigonStripReceiptBits (prodBitEncoding (listBitEncoding physicalRootPortBits) Ledger))
  let emptyRow : Paid := (blackBigonStackReceipt (false,0) [] (0,0),[],1)
  let read := mapOptionProgram coefficient emptyRow
  exact terminalLedgerProductProgram.comp ((mapFramedList read).comp (appendFramedList Slot))

private abbrev Step := fieldedCheckerboardStepBits
local notation "State" => checkerboardReplayStateBits G k
local notation "Prices" => blackBigonStackFanLedgersBits G k

attribute [local irreducible] checkerboardDegreeTwoInputProgram degreeTwoPricedRootReplayProgram

section Typed

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S} {words : WordDag ℕ n}

end Typed

end SymPlGH.Record
