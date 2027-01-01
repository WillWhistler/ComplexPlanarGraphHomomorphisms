module

public import SymPlGH.Problem.Checkerboard.CheckerboardClosedOwnerVM
public import SymPlGH.Problem.Terminal.TerminalFoldedCoefficientRecord

/-!
# Attach the old-only coefficient record to the actual closed report

The cup and detached addresses are read on the tape shared by the two
grouped roots. The old-only roots keep the actual surviving site order.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2750

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Report" => ClosedWordOwnerReport Kind a w cols
local notation "ReportBits" => closedWordOwnerReportBits kindBits a w cols
local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "VMBits" => closedOwnerVMBits kindBits a w cols
local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols)
  originalDecoderOccurrencesBits kindBits
local notation "Tape" => terminalOwnerLedgerTapeBits kindBits a w
local notation "Read" => checkerboardTerminalReadBits
local notation "Roots" => terminalOwnerRootsBits cols
local notation "Suffix" => prodBitEncoding originalDecoderOccurrencesBits (Registry)
local notation "Result" => terminalFoldedCoefficientRecordBits

attribute [local irreducible] terminalFoldedCoefficientRecordProgram terminalWordOwnerReportTapeProgram

/-- The program attaching the old-only coefficient record to the closed replay. -/
def checkerboardClosedFoldedCoefficientsProgram (column : Fin cols) :
    Program VM (Option TerminalFoldedCoefficientRecord) (VMBits) (optionBitEncoding (Result)) := by
  let report := projectFirst (ReportBits) (Tape)
  let header := (projectFirst (prodBitEncoding (Read) (OwnerBits)) (Roots)).comp report
  let read := (projectFirst (Read) (OwnerBits)).comp header
  let owners := (projectSecond (Read) (OwnerBits)).comp header
  let old := (projectFirst numberedFoldedReplayOwnersBits (Suffix)).comp owners
  let registry := (projectSecond originalDecoderOccurrencesBits (Registry)).comp
    ((projectSecond numberedFoldedReplayOwnersBits (Suffix)).comp owners)
  let words := (projectFirst addressedWordBits checkerboardReplayTerminalReceiptBits).comp read
  let count := (lengthFramedList addressedWordRowBits).comp words
  exact (terminalFoldedCoefficientRecordProgram kindBits column).comp (old.fanout (count.fanout registry))

/-- The closed folded coefficients of a closed record at a column are the terminal folded
    coefficient record at that column of `closed.1.1.2.1`, the length of `closed.1.1.1.1`, and
    `closed.1.1.2.2.2`. -/
theorem checkerboardClosedFoldedCoefficientsProgram_run (column : Fin cols) (closed : VM) :
    (checkerboardClosedFoldedCoefficientsProgram kindBits column).run closed =
      (terminalFoldedCoefficientRecordProgram kindBits column).run
        (closed.1.1.2.1,closed.1.1.1.1.length,closed.1.1.2.2.2) := by
  simp only [checkerboardClosedFoldedCoefficientsProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,lengthFramedList_run]

/-- A closed owner VM input with its coefficient record. -/
abbrev ClosedOwnerWithCoefficients (Kind : Type) (a w cols : ℕ) :=
  ClosedOwnerVM Kind a w cols × TerminalFoldedCoefficientRecord

/-- The bit encoding of `ClosedOwnerWithCoefficients Kind a w cols`. -/
abbrev closedOwnerWithCoefficientsBits (a w cols : ℕ) : BitEncoding (ClosedOwnerWithCoefficients Kind a w cols) :=
  prodBitEncoding (closedOwnerVMBits kindBits a w cols) (Result)

/-- Extend the same compiled report by the ordered old-only
coefficients. The grouped roots and compiled ledger are unchanged. -/
def checkerboardClosedOwnerWithCoefficientsProgram {A : Type} {bits : BitEncoding A}
    (machine : Program A (Option VM) bits (optionBitEncoding (VMBits)))
    (column : Fin cols) (fallback : VM) :
    Program A (Option (ClosedOwnerWithCoefficients Kind a w cols)) bits
      (optionBitEncoding (closedOwnerWithCoefficientsBits kindBits a w cols)) := by
  let assembly := (checkerboardClosedFoldedCoefficientsProgram kindBits column).comp (projectFirst (VMBits) bits)
  exact followWithOptionalWrite machine assembly fallback ([],[],[])

/-- The program runs the machine on the input and pairs the closed record it returns with that
    record's folded coefficients at the column; it returns `none` when the machine or the
    coefficient program does. -/
theorem checkerboardClosedOwnerWithCoefficientsProgram_run {A : Type} {bits : BitEncoding A}
    (machine : Program A (Option VM) bits (optionBitEncoding (VMBits))) (column : Fin cols) (fallback : VM)
    (input : A) :
    (checkerboardClosedOwnerWithCoefficientsProgram kindBits machine column fallback).run input =
      (machine.run input).bind (fun closed =>
        ((checkerboardClosedFoldedCoefficientsProgram kindBits column).run closed).map (fun out => (closed,out))) := by
  simp only [checkerboardClosedOwnerWithCoefficientsProgram, followWithOptionalWrite_run, Program.comp_run,
      projectFirst_run]

end SymPlGH.Record
