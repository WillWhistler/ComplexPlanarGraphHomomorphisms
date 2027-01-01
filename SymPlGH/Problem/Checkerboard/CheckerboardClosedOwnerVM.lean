module

public import SymPlGH.Problem.Checkerboard.CheckerboardTerminalOwnerTape
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoWordOwner
public import SymPlGH.Problem.Original.OriginalDecoderOwnerRows
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# The closed replay's record VM input
Coded through the original occurrence catalogue and the two printed roots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The owner report of the closed replay. -/
abbrev ClosedWordOwnerReport (Kind : Type) (a w cols : ℕ) :=
  CheckerboardTerminalOwnerReport
    (NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols) cols

/-- The bit encoding of `ClosedWordOwnerReport Kind a w cols`. -/
abbrev closedWordOwnerReportBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (ClosedWordOwnerReport Kind a w cols) :=
  checkerboardTerminalOwnerReportBits
    (numberedWordReplayOwnersBits originalDecoderOccurrencesBits kindBits) cols

/-- The record VM input of the closed replay. -/
abbrev ClosedOwnerVM (Kind : Type) (a w cols : ℕ) :=
  ClosedWordOwnerReport Kind a w cols × TerminalOwnerLedgerTape Kind a w

/-- The bit encoding of `ClosedOwnerVM Kind a w cols`. -/
abbrev closedOwnerVMBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (ClosedOwnerVM Kind a w cols) :=
  prodBitEncoding (closedWordOwnerReportBits kindBits a w cols) (terminalOwnerLedgerTapeBits kindBits a w)

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols)
  originalDecoderOccurrencesBits kindBits
local notation "Report" => ClosedWordOwnerReport Kind a w cols
local notation "ReportBits" => closedWordOwnerReportBits kindBits a w cols
local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Suffix" => prodBitEncoding originalDecoderOccurrencesBits (Registry)
local notation "Read" => checkerboardTerminalReadBits
local notation "Roots" => terminalOwnerRootsBits cols

def terminalWordRegistryProgram :
    Program Owners (WordOwnerRegistry Kind a w cols) (OwnerBits) (Registry) :=
  (projectSecond originalDecoderOccurrencesBits (Registry)).comp
    (projectSecond numberedFoldedReplayOwnersBits (Suffix))

@[simp] theorem terminalWordRegistryProgram_run (owners : Owners) :
    (terminalWordRegistryProgram kindBits).run owners = owners.2.2 := rfl

attribute [local irreducible] terminalOwnerLedgerTapeProgram

set_option maxRecDepth 2750 in
/-- Resolve the chart from the occurrence catalogue stored by the closed run. -/
def terminalWordOwnerReportTapeProgram (positive : 0 < cols) :
    Program Report (TerminalOwnerLedgerTape Kind a w) (ReportBits)
      (terminalOwnerLedgerTapeBits kindBits a w) := by
  let reported := projectFirst (prodBitEncoding (Read) (OwnerBits)) (Roots)
  let owners := (projectSecond (Read) (OwnerBits)).comp reported
  let suffix := (projectSecond numberedFoldedReplayOwnersBits (Suffix)).comp owners
  let labels := (flattenFramedList labelOccurrenceBits).comp
    ((projectFirst originalDecoderOccurrencesBits (Registry)).comp suffix)
  let registry := (terminalWordRegistryProgram kindBits).comp owners
  let roots := projectSecond (prodBitEncoding (Read) (OwnerBits)) (Roots)
  exact (terminalOwnerLedgerTapeProgram kindBits positive).comp (labels.fanout (registry.fanout roots))

/-- The report tape of a report is the terminal owner ledger tape of the flattened `out.1.2.2.1`,
    of `out.1.2.2.2`, and of `out.2`. -/
theorem terminalWordOwnerReportTapeProgram_run (positive : 0 < cols) (out : Report) :
    (terminalWordOwnerReportTapeProgram kindBits positive).run out =
      (terminalOwnerLedgerTapeProgram kindBits positive).run (out.1.2.2.1.flatten,out.1.2.2.2,out.2) := by
  simp only [terminalWordOwnerReportTapeProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,flattenFramedList_run,terminalWordRegistryProgram_run]

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Context : Type} {bits : BitEncoding Context}

attribute [local irreducible] checkerboardClosedReplayOwnerRootProgram terminalWordOwnerReportTapeProgram

set_option maxRecDepth 2750 in
/-- Retain the closed receipt with its compiled tape and both root addresses. -/
def checkerboardClosedOwnerVMProgram
    (replay : Program Context (Option (CheckerboardReplayState G k × Owners)) bits
      (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) (OwnerBits))))
    (positive : 0 < cols) (left right : Fin cols) (fallback : Owners) :
    Program Context (Option (ClosedOwnerVM Kind a w cols)) bits
      (optionBitEncoding (closedOwnerVMBits kindBits a w cols)) := by
  let report := checkerboardClosedReplayOwnerRootProgram kindBits (OwnerBits)
    (terminalWordRegistryProgram kindBits) left right replay fallback
  let read : Program Report (ClosedOwnerVM Kind a w cols) (ReportBits)
      (closedOwnerVMBits kindBits a w cols) :=
    (Program.identity (ReportBits)).fanout (terminalWordOwnerReportTapeProgram kindBits positive)
  let empty : CheckerboardTerminalRead := ([],0,(0,0),[],[])
  let defaultReport : Report := ((empty,fallback),((0,left),(0,right)))
  exact (mapOptionProgram read defaultReport).comp report

local notation "Replay" => Program Context (Option (CheckerboardReplayState G k × Owners)) bits
  (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) (OwnerBits)))

set_option maxRecDepth 2800 in
/-- The closed owner VM program runs the closed replay owner root program on the terminal word
    registry. -/
theorem checkerboardClosedOwnerVMProgram_run (replay : Replay)
    (positive : 0 < cols) (left right : Fin cols) (fallback : Owners) (x : Context) :
    (checkerboardClosedOwnerVMProgram kindBits replay positive left right fallback).run x =
      ((checkerboardClosedReplayOwnerRootProgram kindBits (OwnerBits)
        (terminalWordRegistryProgram kindBits) left right replay fallback).run x).map
        (fun out => (out,(terminalWordOwnerReportTapeProgram kindBits positive).run out)) := by
  simp only [checkerboardClosedOwnerVMProgram,Program.comp_run,mapOptionProgram_run]
  rfl

set_option maxRecDepth 2800 in
/-- The report, occurrence chart and flattened ledger all come from the same
successful numbered close. The two exact root slots remain in the result. -/
theorem checkerboardClosedOwnerVMProgram_afterClosedFold (replay : Replay) (positive : 0 < cols) (left right : Fin cols)
    (fallback : Owners) (x : Context) (old : CheckerboardReplayState G k) (owners : Owners)
    (output : CheckerboardTerminalRead) (closed : replay.run x = some (old.afterClosedFold output,owners))
    (aligned : owners.2.2.1.length = output.1.length)
    (live : ∀ slot ∈ owners.2.2.1, slot < owners.2.2.2.length)
    (leftWord : output.2.2.1.1 < output.1.length) (rightWord : output.2.2.1.2 < output.1.length) :
    ∃ roots : TerminalOwnerRoots cols,
      (checkerboardClosedOwnerVMProgram kindBits replay positive left right fallback).run x =
        some (((output,owners),roots),
          (terminalOwnerLedgerTapeProgram kindBits positive).run (owners.2.1.flatten,owners.2.2,roots)) ∧
      TerminalOwnerRootAt output owners.2.2 output.2.2.1.1 left roots.1 ∧
      TerminalOwnerRootAt output owners.2.2 output.2.2.1.2 right roots.2 := by
  obtain ⟨roots,read,l,r⟩ := checkerboardClosedReplayOwnerRootProgram_afterClosedFold kindBits (OwnerBits)
    (terminalWordRegistryProgram kindBits) left right replay fallback x old owners output closed
    (by simpa only [terminalWordRegistryProgram_run] using aligned)
    (by simpa only [terminalWordRegistryProgram_run] using live) leftWord rightWord
  refine ⟨roots,?_,?_,?_⟩
  · rw [checkerboardClosedOwnerVMProgram_run,read,Option.map_some,terminalWordOwnerReportTapeProgram_run]
  · simpa only [terminalWordRegistryProgram_run] using l
  · simpa only [terminalWordRegistryProgram_run] using r

end SymPlGH.Record
