module

public import SymPlGH.Problem.Checkerboard.CheckerboardTerminalOwnerRoots

/-!
# The occupied roots of the actual closed replay report
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

/-- The owner report of the terminal read. -/
abbrev CheckerboardTerminalOwnerReport (Owners : Type) (cols : ℕ) :=
  (CheckerboardTerminalRead × Owners) × TerminalOwnerRoots cols

/-- The bit encoding of `CheckerboardTerminalOwnerReport Owners cols`. -/
abbrev checkerboardTerminalOwnerReportBits {Owners : Type} (ownerBits : BitEncoding Owners) (cols : ℕ) :
    BitEncoding (CheckerboardTerminalOwnerReport Owners cols) :=
  prodBitEncoding (prodBitEncoding checkerboardTerminalReadBits ownerBits) (terminalOwnerRootsBits cols)

variable {Kind Owners : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) (ownerBits : BitEncoding Owners)
  (registry : Program Owners (WordOwnerRegistry Kind a w cols) ownerBits (wordOwnerRegistryBits kindBits))
  (left right : Fin cols)

abbrev CheckerboardOwnerRootReport.Read := checkerboardTerminalReadBits
open CheckerboardOwnerRootReport
local notation "Report" => prodBitEncoding Read ownerBits
local notation "Roots" => terminalOwnerRootsBits cols
local notation "Result" => checkerboardTerminalOwnerReportBits ownerBits cols

attribute [local irreducible] checkerboardTerminalOwnerRootsProgram

set_option maxRecDepth 2600 in
/-- The program reporting the occupied roots of the closed replay. -/
def checkerboardTerminalOwnerRootReportProgram :
    Program (CheckerboardTerminalRead × Owners) (Option (CheckerboardTerminalOwnerReport Owners cols))
      (Report) (optionBitEncoding (Result)) := by
  let core := projectFirst Read ownerBits
  let owners := projectSecond Read ownerBits
  let read := (checkerboardTerminalOwnerRootsProgram kindBits left right).comp (core.fanout (registry.comp owners))
  let retain := (optionSome (Result)).comp (swapProduct (Roots) (Report))
  exact (bindOptionWithRetained retain ((0,left),(0,right))).comp (read.fanout (Program.identity (Report)))

/-- The terminal owner root report program reads the terminal owner roots against the registry. -/
theorem checkerboardTerminalOwnerRootReportProgram_run (input : CheckerboardTerminalRead) (owners : Owners) :
    (checkerboardTerminalOwnerRootReportProgram kindBits ownerBits registry left right).run (input,owners) =
      ((checkerboardTerminalOwnerRootsProgram kindBits left right).run (input,registry.run owners)).map
        (fun roots => ((input,owners),roots)) := by
  simp only [checkerboardTerminalOwnerRootReportProgram,Program.comp_run,Program.fanout_run,
    Program.identity_run,bindOptionWithRetained_run,projectFirst_run,projectSecond_run,optionSome_run,swapProduct_run]
  cases (checkerboardTerminalOwnerRootsProgram kindBits left right).run (input,registry.run owners) <;> rfl

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Context : Type} {bits : BitEncoding Context}
  (replay : Program Context (Option (CheckerboardReplayState G k × Owners)) bits
    (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) ownerBits)))

attribute [local irreducible] checkerboardOwnerReplayReportProgram checkerboardTerminalOwnerRootReportProgram

set_option maxRecDepth 2600 in
/-- Both root addresses come from the final report's own registry. -/
def checkerboardClosedReplayOwnerRootProgram (fallback : Owners) :
    Program Context (Option (CheckerboardTerminalOwnerReport Owners cols)) bits (optionBitEncoding (Result)) := by
  let read := checkerboardOwnerReplayReportProgram ownerBits replay fallback
  let roots := checkerboardTerminalOwnerRootReportProgram kindBits ownerBits registry left right
  let call := roots.comp (projectFirst (Report) unitBitEncoding)
  exact (bindOptionWithRetained call (([],0,(0,0),[],[]),fallback)).comp
    (read.fanout (constant bits unitBitEncoding ()))

/-- The closed replay owner root program reads the owner roots from the closed replay report. -/
theorem checkerboardClosedReplayOwnerRootProgram_run (fallback : Owners) (x : Context) :
    (checkerboardClosedReplayOwnerRootProgram kindBits ownerBits registry left right replay fallback).run x =
      ((checkerboardOwnerReplayReportProgram ownerBits replay fallback).run x).bind
        (checkerboardTerminalOwnerRootReportProgram kindBits ownerBits registry left right).run := by
  simp only [checkerboardClosedReplayOwnerRootProgram,Program.comp_run,Program.fanout_run,bindOptionWithRetained_run,
    projectFirst_run,constant_run]

set_option maxRecDepth 2550 in
/-- A successful final clock passes the literal printed handles and
the live owner registry from the same chronological execution. -/
theorem checkerboardClosedReplayOwnerRootProgram_afterClosedFold
    (fallback : Owners) (x : Context) (old : CheckerboardReplayState G k) (owners : Owners)
    (output : CheckerboardTerminalRead) (closed : replay.run x = some (old.afterClosedFold output,owners))
    (aligned : (registry.run owners).1.length = output.1.length)
    (live : ∀ slot ∈ (registry.run owners).1, slot < (registry.run owners).2.length)
    (leftWord : output.2.2.1.1 < output.1.length) (rightWord : output.2.2.1.2 < output.1.length) :
    ∃ roots : TerminalOwnerRoots cols,
      (checkerboardClosedReplayOwnerRootProgram kindBits ownerBits registry left right replay fallback).run x =
        some ((output,owners),roots) ∧
      TerminalOwnerRootAt output (registry.run owners) output.2.2.1.1 left roots.1 ∧
      TerminalOwnerRootAt output (registry.run owners) output.2.2.1.2 right roots.2 := by
  obtain ⟨roots,read,l,r⟩ := checkerboardTerminalOwnerRootsProgram_atRegisteredWords kindBits left right output
    (registry.run owners) aligned live leftWord rightWord
  refine ⟨roots,?_,l,r⟩
  rw [checkerboardClosedReplayOwnerRootProgram_run,
    checkerboardOwnerReplayReportProgram_afterClosedFold ownerBits replay fallback x old owners output closed,
    Option.bind_some,checkerboardTerminalOwnerRootReportProgram_run,read,Option.map_some]

end SymPlGH.Record
