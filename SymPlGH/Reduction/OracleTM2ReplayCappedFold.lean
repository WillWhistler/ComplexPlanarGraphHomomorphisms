module

public import SymPlGH.Reduction.OracleTM2ReplayStateStepProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Capped physical replay of an oracle-answer list

The standard TM2 fold enforces a unary bound on every live state word.
When the displayed semantic prefixes fit that bound, the physical fold
returns the exact semantic answer replay.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Failed replay states remain failed after any answer prefix. -/
theorem replayStateStep_failure (m : OracleTM2)
    (answers : List (List Bool)) :
    stateAfter (fun pair => m.replayStateStep pair.1 pair.2)
      none answers = none := by
  induction answers with
  | nil => rfl
  | cons answer rest ih =>
      change stateAfter
        (fun pair => m.replayStateStep pair.1 pair.2)
        (m.replayStateStep none answer) rest = none
      simpa [replayStateStep] using ih

/-- The recursive answer replay is one option-valued step followed by
replay of the remaining answers. -/
theorem replayAnswers_cons_replayOne (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg)
    (answer : List Bool) (rest : List (List Bool)) :
    m.replayAnswers fuel cfg (answer :: rest) =
      (m.replayOne fuel cfg answer).bind
        (fun next => m.replayAnswers fuel next rest) := by
  cases h : m.queryAtFuel fuel cfg with
  | none => simp [replayAnswers, replayOne, h]
  | some entry => simp [replayAnswers, replayOne, h]

/-- The semantic left fold agrees with recursive transcript replay. -/
theorem replayStateStep_stateAfter (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg)
    (answers : List (List Bool)) :
    stateAfter (fun pair => m.replayStateStep pair.1 pair.2)
      (some (fuel, cfg)) answers =
      (m.replayAnswers fuel cfg answers).map
        (fun next => (fuel, next)) := by
  induction answers generalizing cfg with
  | nil => rfl
  | cons answer rest ih =>
      change stateAfter
        (fun pair => m.replayStateStep pair.1 pair.2)
        (m.replayStateStep (some (fuel, cfg)) answer) rest =
        (m.replayAnswers fuel cfg (answer :: rest)).map
          (fun next => (fuel, next))
      rw [m.replayAnswers_cons_replayOne]
      change stateAfter
        (fun pair => m.replayStateStep pair.1 pair.2)
        ((m.replayOne fuel cfg answer).map
          (fun next => (fuel, next))) rest = _
      cases h : m.replayOne fuel cfg answer with
      | none =>
          simpa [h] using m.replayStateStep_failure rest
      | some next =>
          simpa [h] using ih next

/-- A standard-TM2 fold with an explicit unary size cap. -/
noncomputable def replayCappedFoldProgram (m : OracleTM2) :
    Program
      ((ℕ × Option (ℕ × m.Cfg)) × List (List Bool))
      (ℕ × Option (ℕ × m.Cfg))
      (inputEncoding (cappedThreadStateEncoding
        (replayStateBitEncoding m)) bitstringEncoding)
      (cappedThreadStateEncoding (replayStateBitEncoding m)) :=
  cappedThreadFold (replayStateBitEncoding m)
    bitstringEncoding m.replayStateStepProgram none

/-- The capped physical fold returns recursive answer replay whenever
each displayed semantic prefix fits the supplied cap. -/
theorem replayCappedFoldProgram_run_of_prefixBound
    (m : OracleTM2)
    (cap fuel : ℕ) (cfg : m.Cfg)
    (answers : List (List Bool))
    (hprefix : ∀ consumed remaining,
      answers = consumed ++ remaining →
      (replayStateBitEncoding m).size
        ((m.replayAnswers fuel cfg consumed).map
          (fun next => (fuel, next))) ≤ cap) :
    m.replayCappedFoldProgram.run
        ((cap, some (fuel, cfg)), answers) =
      (cap, (m.replayAnswers fuel cfg answers).map
        (fun next => (fuel, next))) := by
  have hrun := cappedThreadFold_run_of_prefixBound
    (replayStateBitEncoding m) bitstringEncoding
    m.replayStateStepProgram none
    (some (fuel, cfg)) cap answers (by
      intro consumed remaining heq
      have hstep : m.replayStateStepProgram.run =
          (fun pair => m.replayStateStep pair.1 pair.2) := by
        funext pair
        exact m.replayStateStepProgram_run pair.1 pair.2
      rw [hstep, m.replayStateStep_stateAfter]
      exact hprefix consumed remaining heq)
  change (cappedThreadFold (replayStateBitEncoding m)
      bitstringEncoding m.replayStateStepProgram none).run
      ((cap, some (fuel, cfg)), answers) = _
  rw [hrun, foldWords_eq_stateAfter]
  have hstep : m.replayStateStepProgram.run =
      (fun pair => m.replayStateStep pair.1 pair.2) := by
    funext pair
    exact m.replayStateStepProgram_run pair.1 pair.2
  rw [hstep]
  exact congrArg (fun state => (cap, state))
    (m.replayStateStep_stateAfter fuel cfg answers)

end PlanarHom.Complexity.OracleTM2
