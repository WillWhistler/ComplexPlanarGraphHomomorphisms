module

public import SymPlGH.Problem.Checkerboard.CheckerboardClosedReplayOutput

/-!
# Read the terminal tape together with its coefficient archive
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Owners : Type} (ownerBits : BitEncoding Owners)

abbrev CheckerboardOwnerTerminalReport.Terminal := prodBitEncoding addressedWordBits checkerboardReplayTerminalReceiptBits
open CheckerboardOwnerTerminalReport
local notation "Core" => CheckerboardReplayState G k
local notation "State" => checkerboardReplayStateBits G k
local notation "Pair" => prodBitEncoding (State) ownerBits
local notation "Report" => prodBitEncoding Terminal ownerBits
local notation "Read" => (AddressedWord × CheckerboardReplayTerminalReceipt)

set_option maxRecDepth 2000 in
/-- A successful closed read retains the coefficient archive
of the very same chronological state. -/
def checkerboardOwnerTerminalReportProgram (fallback : Owners) :
    Program (Core × Owners) (Option (Read × Owners)) (Pair) (optionBitEncoding (Report)) := by
  let read := (checkerboardClosedReplayOutputProgram (G := G) (k := k)).comp (projectFirst (State) ownerBits)
  let retain := (optionSome ownerBits).comp
    ((projectSecond (State) ownerBits).comp (projectSecond Terminal (Pair)))
  exact followWithOptionalWrite read retain ([],0,(0,0),[],[]) fallback

/-- The terminal report pairs the closed replay output of the core, when it exists, with the
    owners; otherwise it is `none`. -/
theorem checkerboardOwnerTerminalReportProgram_run (fallback : Owners) (core : Core) (owners : Owners) :
    (checkerboardOwnerTerminalReportProgram ownerBits fallback).run (core,owners) =
      ((checkerboardClosedReplayOutputProgram (G := G) (k := k)).run core).map (fun output => (output,owners)) := by
  simp only [checkerboardOwnerTerminalReportProgram,followWithOptionalWrite_run,Program.comp_run,
    projectFirst_run,projectSecond_run,optionSome_run]
  cases (checkerboardClosedReplayOutputProgram (G := G) (k := k)).run core <;> rfl

variable {Input : Type} {bits : BitEncoding Input}
  (replay : Program Input (Option (CheckerboardReplayState G k × Owners)) bits
    (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) ownerBits)))

/-- Read the successful last state of a costed replay. -/
def checkerboardOwnerReplayReportProgram (fallback : Owners) :
    Program Input (Option (Read × Owners)) bits (optionBitEncoding (Report)) :=
  (bindOptionWithRetained
    ((checkerboardOwnerTerminalReportProgram ownerBits fallback).comp (projectFirst (Pair) unitBitEncoding))
    ((default : Core),fallback)).comp (replay.fanout (constant bits unitBitEncoding ()))

/-- Running `checkerboardOwnerReplayReportProgram` on `x` returns `(replay.run x).bind
    (checkerboardOwnerTerminalReportProgram ownerBits fallback).run`. -/
theorem checkerboardOwnerReplayReportProgram_run (fallback : Owners) (x : Input) :
    (checkerboardOwnerReplayReportProgram ownerBits replay fallback).run x =
      (replay.run x).bind (checkerboardOwnerTerminalReportProgram ownerBits fallback).run := by
  simp only [checkerboardOwnerReplayReportProgram,Program.comp_run,Program.fanout_run,constant_run,
    bindOptionWithRetained_run,projectFirst_run]

/-- In the closed branch the tape, both grouped handles, host
postorder and the coefficient archive come from one execution. -/
theorem checkerboardOwnerReplayReportProgram_afterClosedFold (fallback : Owners) (x : Input)
    (old : Core) (owners : Owners) (output : Read)
    (last : replay.run x = some (old.afterClosedFold output,owners)) :
    (checkerboardOwnerReplayReportProgram ownerBits replay fallback).run x = some (output,owners) := by
  rw [checkerboardOwnerReplayReportProgram_run,last,Option.bind_some,checkerboardOwnerTerminalReportProgram_run,
    checkerboardClosedReplayOutputProgram_afterClosedFold,Option.map_some]

end SymPlGH.Record
