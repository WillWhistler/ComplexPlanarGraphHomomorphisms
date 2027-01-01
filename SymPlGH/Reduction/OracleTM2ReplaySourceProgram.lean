module

public import SymPlGH.Reduction.OracleTM2ReplaySourceCapProgram
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# Source-paid physical replay of an answer list

The source word supplies unary scan fuel and the raw input. A fixed
polynomial of its physical length is printed as the fold's unary cap;
the initial complete configuration is built by its physical stack writer.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Encoded source, followed by the framed raw-answer list. -/
noncomputable def replaySourceInputEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      ((ℕ × List Bool) × List (List Bool)) :=
  prodBitEncoding (replaySourceBitEncoding m)
    (listBitEncoding bitstringEncoding)

/-- Physical source-paid replay. Malformed or oversized answer histories
are handled by the capped fold's total reset behavior. -/
noncomputable def replaySourceProgram (m : OracleTM2) :
    Program ((ℕ × List Bool) × List (List Bool))
      (Option (ℕ × m.Cfg))
      (replaySourceInputEncoding m)
      (replayStateBitEncoding m) := by
  let B := bitstringEncoding
  let U := unaryNatBitEncoding
  let F := scanFuelBitEncoding
  let C := cfgBitEncoding m
  let Scan := scanInputBitEncoding m
  let State := replayStateBitEncoding m
  let Source := replaySourceBitEncoding m
  let Answers := listBitEncoding B
  let I := replaySourceInputEncoding m
  let source : Program _ _ I Source :=
    projectFirst Source Answers
  let answers : Program _ _ I Answers :=
    projectSecond Source Answers
  let rawInput : Program _ _ I B :=
    (planarHomProjectSecond F B).comp source
  let fuel : Program _ _ I F :=
    (planarHomProjectFirst F B).comp source
  let initialCfg : Program _ _ I C :=
    m.initialConfigurationProgram.comp rawInput
  let initialScan : Program _ _ I Scan :=
    planarHomFanout fuel initialCfg
  let initialState : Program _ _ I State :=
    (optionSome Scan).comp initialScan
  let cap : Program _ _ I U :=
    m.replaySourceCapProgram.comp source
  let folded : Program _ _ I (cappedThreadStateEncoding State) :=
    m.replayCappedFoldProgram.comp
      ((cap.fanout initialState).fanout answers)
  exact (projectSecond U State).comp folded

/-- The replay source program runs the capped replay fold from the initial configuration over the
    answers. -/
@[simp] theorem replaySourceProgram_run (m : OracleTM2)
    (fuel : ℕ) (input : List Bool)
    (answers : List (List Bool)) :
    m.replaySourceProgram.run ((fuel, input), answers) =
      (m.replayCappedFoldProgram.run
        ((m.replaySourceCapPolynomial.eval
            ((m.replaySourceBitEncoding).size (fuel, input)),
          some (fuel, m.initial input)), answers)).2 := by
  rw [replaySourceProgram]
  dsimp only [Program.comp, Program.fanout,
    Program.transport, Function.comp]
  simp only [Function.comp_apply,
    projectFirst_run, projectSecond_run,
    planarHomProjectFirst_run, planarHomProjectSecond_run,
    planarHomFanout_run, initialConfigurationProgram_run,
    optionSome_run, replaySourceCapProgram_run]

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

/-- The source-paid physical replay exactly matches the answer replay
of every genuine charged oracle run within the supplied scan fuel. -/
theorem replaySourceProgram_run_of_chargedRun
    {m : OracleTM2} {oracle : Bits → Bits}
    (input : Bits) (finish : m.Cfg)
    (steps cost fuel : ℕ)
    (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) finish
      steps cost transcript)
    (hbudget : cost ≤ fuel) :
    m.replaySourceProgram.run
      ((fuel, input), transcript.map Prod.snd) =
      (m.replayAnswers fuel (m.initial input)
        (transcript.map Prod.snd)).map
          (fun next => (fuel, next)) := by
  rw [m.replaySourceProgram_run]
  rw [replayCappedFoldProgram_run_of_chargedRun_cap
    input finish steps cost fuel transcript h hbudget
    (m.replaySourceCapPolynomial.eval
      ((m.replaySourceBitEncoding).size (fuel, input)))
    (m.replaySourceCap_le_polynomial fuel input)]

end PlanarHom.Complexity.OracleTM2.Run
