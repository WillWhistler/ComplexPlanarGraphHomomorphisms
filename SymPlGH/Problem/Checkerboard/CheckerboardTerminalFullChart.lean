module

public import SymPlGH.Problem.Checkerboard.CheckerboardClosedOwnerVM

/-!
# Bind the grouped roots and the original coefficient sockets together

The original paid coefficient rows add their physical corner occurrences.
The shared socket name identifies the logical variable at both ends.
The two grouped root addresses on the raw tape stay fixed.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2650

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The ordered physical corners and the representative-first roster. -/
abbrev TerminalOccurrenceChart := List CornerAddress × (ℕ × List ℕ)

/-- The bit encoding of `TerminalOccurrenceChart`. -/
abbrev terminalOccurrenceChartBits : BitEncoding TerminalOccurrenceChart :=
  prodBitEncoding (listBitEncoding cornerAddressBits) nativeOccurrenceChartBits

/-- The bit encoding of `List (List LabelOccurrence)`. -/
abbrev terminalPaidOccurrenceRowsBits : BitEncoding (List (List LabelOccurrence)) :=
  listBitEncoding (listBitEncoding labelOccurrenceBits)

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Report" => ClosedWordOwnerReport Kind a w cols
local notation "ReportBits" => closedWordOwnerReportBits kindBits a w cols
local notation "Tape" => TerminalOwnerLedgerTape Kind a w
local notation "TapeBits" => terminalOwnerLedgerTapeBits kindBits a w
local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols)
  originalDecoderOccurrencesBits kindBits
local notation "Read" => checkerboardTerminalReadBits
local notation "Roots" => terminalOwnerRootsBits cols
local notation "Suffix" => prodBitEncoding originalDecoderOccurrencesBits (Registry)
local notation "Atlas" => terminalPaidOccurrenceRowsBits
local notation "Input" => prodBitEncoding (ReportBits) (Atlas)

abbrev CheckerboardTerminalFullChart.Chart := terminalOccurrenceChartBits
open CheckerboardTerminalFullChart

attribute [local irreducible] terminalOwnerLedgerTapeProgram occurrenceRosterProgram

/-- Bind the actual terminal tape after adding the immutable old-only
site rows to the shared chart. Retain the corner order for local reads. -/
def terminalWordOwnerFullTapeProgram (positive : 0 < cols) :
    Program (Report × List (List LabelOccurrence)) (Tape × TerminalOccurrenceChart) (Input)
      (prodBitEncoding (TapeBits) Chart) := by
  let report := projectFirst (ReportBits) (Atlas)
  let header := (projectFirst (prodBitEncoding (Read) (OwnerBits)) (Roots)).comp report
  let roots := (projectSecond (prodBitEncoding (Read) (OwnerBits)) (Roots)).comp report
  let owners := (projectSecond (Read) (OwnerBits)).comp header
  let suffix := (projectSecond numberedFoldedReplayOwnersBits (Suffix)).comp owners
  let registered := (projectFirst originalDecoderOccurrencesBits (Registry)).comp suffix
  let registry := (projectSecond originalDecoderOccurrencesBits (Registry)).comp suffix
  let flatten := flattenFramedList labelOccurrenceBits
  let old := flatten.comp (projectSecond (ReportBits) (Atlas))
  let labels := (appendFramedList labelOccurrenceBits).comp ((flatten.comp registered).fanout old)
  let tape := (terminalOwnerLedgerTapeProgram kindBits positive).comp (labels.fanout (registry.fanout roots))
  exact tape.fanout (occurrenceRosterProgram.comp labels)

end SymPlGH.Record
