module

public import SymPlGH.Reduction.OracleTM2OutputWordProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Physical output readout after oracle-answer replay

After the supplied answer history is installed, one final bounded ordinary
scan reaches the machine's halt. The designated output stack is read
through its fixed Boolean alphabet and returned as an optional raw word.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Standard-TM2 final scan and output-stack readout from the source-paid
replay state. -/
noncomputable def replayOutputWordProgram (m : OracleTM2) :
    Program ((ℕ × List Bool) × List (List Bool))
      (Option (List Bool))
      (replaySourceInputEncoding m)
      (optionBitEncoding bitstringEncoding) :=
  (mapOptionProgram
    (m.outputWordProgram.comp m.ordinaryAdvanceProgram)
    (0, m.initial [])).comp
      m.replaySourceProgram

/-- The replay output program reads the output of the replayed configuration. -/
@[simp] theorem replayOutputWordProgram_run (m : OracleTM2)
    (fuel : ℕ) (input : List Bool)
    (answers : List (List Bool)) :
    m.replayOutputWordProgram.run
      ((fuel, input), answers) =
    (m.replaySourceProgram.run
      ((fuel, input), answers)).map
        (fun pair =>
          m.outputWordProgram.run
            (m.ordinaryAdvance pair.1 pair.2)) := by
  rw [replayOutputWordProgram]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  simp only [mapOptionProgram_run]
  congr 1

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

/-- A complete charged oracle run is recovered by the physical answer
replay, final bounded scan, and output-stack reader. -/
theorem replayOutputWordProgram_run_of_chargedRun
    {m : OracleTM2} {oracle : Bits → Bits}
    (input output : Bits)
    (steps cost fuel : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input)
      (m.final output) steps cost transcript)
    (hbudget : cost ≤ fuel) :
    m.replayOutputWordProgram.run
      ((fuel, input), transcript.map Prod.snd) =
        some output := by
  obtain ⟨remaining, suffixSteps, suffixCost,
    hreplay, hremaining, hsuffixCost⟩ :=
    h.replayAnswers_run transcript hbudget
  have hordinary :
      m.continuation (m.final output) = none := by
    simp [OracleTM2.continuation, OracleTM2.final,
      Turing.haltList]
  have hhalt :
      m.core.tm.step (m.final output) = none := by
    simp [OracleTM2.final, Turing.haltList,
      Turing.FinTM2.step, Turing.TM2.step]
    rfl
  have hscanBudget : suffixSteps ≤ fuel :=
    (hremaining.steps_le.trans hsuffixCost).trans hbudget
  have hscan : m.ordinaryAdvance fuel remaining =
      m.final output :=
    hremaining.ordinaryAdvance_of_empty_halt
      hordinary hhalt fuel hscanBudget
  rw [m.replayOutputWordProgram_run,
    replaySourceProgram_run_of_chargedRun
      input (m.final output) steps cost fuel
      transcript h hbudget,
    hreplay]
  simp only [Option.map_some, hscan]
  exact congrArg some (m.outputWordProgram_final output)

end PlanarHom.Complexity.OracleTM2.Run
