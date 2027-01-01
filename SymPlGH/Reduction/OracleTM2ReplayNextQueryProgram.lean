module

public import SymPlGH.Reduction.OracleTM2ReplaySourceProgram
public import SymPlGH.Reduction.OracleTM2UniformQueryPromise
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Product

/-!
# Physical next-query word after source-paid replay

The replay state is scanned once more. A missing replay state or missing
request returns `none`; a present request returns exactly its raw Boolean
query word, without an extra encoding layer.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Standard-TM2 extraction of the next raw query word after replay. -/
noncomputable def replayNextRawQueryProgram (m : OracleTM2) :
    Program ((ℕ × List Bool) × List (List Bool))
      (Option (List Bool))
      (replaySourceInputEncoding m)
      (optionBitEncoding bitstringEncoding) := by
  let B := bitstringEncoding
  let C := cfgBitEncoding m
  let L := labelBitEncoding m
  let Record := prodBitEncoding B (prodBitEncoding C L)
  let Scan := scanInputBitEncoding m
  let queryWord : Program _ _ Record B :=
    projectFirst B (prodBitEncoding C L)
  let fromScan : Program _ _ Scan (optionBitEncoding B) :=
    (mapOptionProgram queryWord
      ([], m.initial [], m.core.tm.main)).comp
      m.queryAtFuelProgram
  let fromState : Program _ _
      (replayStateBitEncoding m)
      (optionBitEncoding (optionBitEncoding B)) :=
    mapOptionProgram fromScan (0, m.initial [])
  exact (optionGetD (optionBitEncoding B) none).comp
    (fromState.comp m.replaySourceProgram)

/-- The next raw query is the query reached from the replayed configuration, if any. -/
@[simp] theorem replayNextRawQueryProgram_run (m : OracleTM2)
    (fuel : ℕ) (input : List Bool)
    (answers : List (List Bool)) :
    m.replayNextRawQueryProgram.run
      ((fuel, input), answers) =
    (m.replaySourceProgram.run
      ((fuel, input), answers)).bind
        (fun pair =>
          (m.queryAtFuel pair.1 pair.2).map Prod.fst) := by
  rw [replayNextRawQueryProgram]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  simp only [optionGetD_run, mapOptionProgram_run]
  cases hstate : m.replaySourceProgram.run
      ((fuel, input), answers) with
  | none => simp
  | some pair =>
      rcases pair with ⟨scanFuel, cfg⟩
      cases hquery : m.queryAtFuel scanFuel cfg with
      | none => simp [hquery]
      | some entry => simp [hquery]

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

/-- On a charged transcript, the physical next-query word is exactly
the semantic raw request of the original oracle machine. -/
theorem replayNextRawQueryProgram_run_of_chargedRun
    {m : OracleTM2} {oracle : Bits → Bits}
    (input : Bits) (finish : m.Cfg)
    (steps cost fuel : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) finish
      steps cost transcript)
    (hbudget : cost ≤ fuel) :
    m.replayNextRawQueryProgram.run
      ((fuel, input), transcript.map Prod.snd) =
      m.rawNextQuery (fun _ => fuel) input
        (transcript.map Prod.snd) := by
  rw [m.replayNextRawQueryProgram_run,
    replaySourceProgram_run_of_chargedRun
      input finish steps cost fuel transcript h hbudget]
  unfold OracleTM2.rawNextQuery
  cases hstate : m.replayAnswers fuel (m.initial input)
      (transcript.map Prod.snd) with
  | none => simp
  | some cfg => simp

end PlanarHom.Complexity.OracleTM2.Run
