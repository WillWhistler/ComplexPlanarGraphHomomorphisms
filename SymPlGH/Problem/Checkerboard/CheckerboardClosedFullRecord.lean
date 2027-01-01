module

public import SymPlGH.Problem.Checkerboard.CheckerboardClosedCoefficients
public import SymPlGH.Problem.Checkerboard.CheckerboardTerminalFullChart

/-!
# The terminal coefficient archive on the full paid chart
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A coefficient catalogue: a count and lists of label occurrences. -/
abbrev PaidCoefficientCatalogue := ℕ × List (List LabelOccurrence)

/-- The bit encoding of `PaidCoefficientCatalogue`, as pairs of `natBitEncoding` and
    `terminalPaidOccurrenceRowsBits`. -/
abbrev paidCoefficientCatalogueBits : BitEncoding PaidCoefficientCatalogue :=
  prodBitEncoding natBitEncoding terminalPaidOccurrenceRowsBits

/-- The full record of the closed replay. -/
abbrev CheckerboardClosedFullRecord (Kind : Type) (a w cols : ℕ) :=
  (ClosedWordOwnerReport Kind a w cols × PaidCoefficientCatalogue) ×
    ((TerminalOwnerLedgerTape Kind a w × TerminalOccurrenceChart) × TerminalFoldedCoefficientRecord)

/-- The bit encoding of `CheckerboardClosedFullRecord Kind a w cols`. -/
abbrev checkerboardClosedFullRecordBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (CheckerboardClosedFullRecord Kind a w cols) :=
  prodBitEncoding (prodBitEncoding (closedWordOwnerReportBits kindBits a w cols) paidCoefficientCatalogueBits)
    (prodBitEncoding (prodBitEncoding (terminalOwnerLedgerTapeBits kindBits a w) terminalOccurrenceChartBits)
      terminalFoldedCoefficientRecordBits)

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

abbrev CheckerboardCheckerboardClosedFullRecord.Atlas := paidCoefficientCatalogueBits
open CheckerboardCheckerboardClosedFullRecord
abbrev CheckerboardCheckerboardClosedFullRecord.Coefficients := terminalFoldedCoefficientRecordBits
private abbrev Chart := terminalOccurrenceChartBits
local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "VMBits" => closedOwnerVMBits kindBits a w cols
local notation "Report" => closedWordOwnerReportBits kindBits a w cols
local notation "Tape" => terminalOwnerLedgerTapeBits kindBits a w
local notation "Staged" => closedOwnerWithCoefficientsBits kindBits a w cols
local notation "Full" => CheckerboardClosedFullRecord Kind a w cols
local notation "FullBits" => checkerboardClosedFullRecordBits kindBits a w cols

def bindFrameAndCoefficients (positive : 0 < cols) :
    Program (ClosedOwnerWithCoefficients Kind a w cols × PaidCoefficientCatalogue) (Option Full)
      (prodBitEncoding (Staged) Atlas) (optionBitEncoding (FullBits)) := by
  let answer := projectFirst (Staged) Atlas
  let report := (projectFirst (Report) (Tape)).comp ((projectFirst (VMBits) Coefficients).comp answer)
  let catalogue := projectSecond (Staged) Atlas
  let occurrences := (projectSecond natBitEncoding terminalPaidOccurrenceRowsBits).comp catalogue
  let chart := (terminalWordOwnerFullTapeProgram kindBits positive).comp (report.fanout occurrences)
  let recipes := (projectSecond (VMBits) Coefficients).comp answer
  exact (optionSome (FullBits)).comp ((report.fanout catalogue).fanout (chart.fanout recipes))

private theorem bindFrameAndCoefficients_run (positive : 0 < cols)
    (old : ClosedOwnerWithCoefficients Kind a w cols) (catalogue : PaidCoefficientCatalogue) :
    (bindFrameAndCoefficients kindBits positive).run (old,catalogue) =
      some ((old.1.1, catalogue), (terminalWordOwnerFullTapeProgram kindBits positive).run (old.1.1, catalogue.2),
          old.2) := by
  simp only [bindFrameAndCoefficients, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      optionSome_run]

variable {Context : Type} {bits : BitEncoding Context}
  (closed : Program Context (Option (ClosedOwnerVM Kind a w cols)) bits
    (optionBitEncoding (closedOwnerVMBits kindBits a w cols)))
  (catalogue : Program Context PaidCoefficientCatalogue bits paidCoefficientCatalogueBits)

attribute [local irreducible] checkerboardClosedOwnerWithCoefficientsProgram terminalWordOwnerFullTapeProgram

/-- Lower the saved coefficients and the official two-root report
using one occurrence chart. Its rows include the original paid sites. -/
def checkerboardClosedFullRecordProgram (positive : 0 < cols) (column : Fin cols) (fallback : VM) :
    Program Context (Option Full) bits (optionBitEncoding (FullBits)) := by
  let saved := checkerboardClosedOwnerWithCoefficientsProgram kindBits closed column fallback
  exact (bindOptionWithRetained (bindFrameAndCoefficients kindBits positive) (fallback,([],[],[]))).comp
    (saved.fanout catalogue)

/-- When `closed` returns `vm` on the context, the full record is `vm.1` with the catalogue output,
    the terminal word owner full tape of `vm.1` and the catalogue tape, and the folded coefficients
    of `vm` at the column; it is `none` when `closed` or the coefficient program fails. -/
theorem checkerboardClosedFullRecordProgram_run (positive : 0 < cols) (column : Fin cols) (fallback : VM)
    (x : Context) :
    (checkerboardClosedFullRecordProgram kindBits closed catalogue positive column fallback).run x =
      (closed.run x).bind (fun vm =>
        ((checkerboardClosedFoldedCoefficientsProgram kindBits column).run vm).map (fun recipes =>
          ((vm.1,catalogue.run x),(terminalWordOwnerFullTapeProgram kindBits positive).run
            (vm.1,(catalogue.run x).2),recipes))) := by
  simp only [checkerboardClosedFullRecordProgram,Program.comp_run,Program.fanout_run,bindOptionWithRetained_run,
    checkerboardClosedOwnerWithCoefficientsProgram_run]
  cases closed.run x with
  | none => rfl
  | some vm =>
    simp only [Option.bind_some,bindFrameAndCoefficients_run]
    generalize (checkerboardClosedFoldedCoefficientsProgram kindBits column).run vm = result
    cases result <;> rfl

end SymPlGH.Record
