module

public import SymPlGH.Reduction.OracleTM2ReplayNextQueryProgram

/-!
# Soundness of capped replay on arbitrary answer histories

The cap may erase a replay state, but it cannot create a false live state.
When a physical replay state is present, it equals the semantic replay of
the same answer history, even if the history is not a genuine transcript.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem cappedReplayState_sound
    (m : OracleTM2)
    (cap : ℕ)
    (actual expected : Option (ℕ × m.Cfg))
    (answers : List (List Bool))
    (hstate : actual = none ∨ actual = expected) :
    (stateAfter
      (cappedThreadStep (replayStateBitEncoding m)
        bitstringEncoding m.replayStateStepProgram none).run
      (cap, actual) answers).2 = none ∨
    (stateAfter
      (cappedThreadStep (replayStateBitEncoding m)
        bitstringEncoding m.replayStateStepProgram none).run
      (cap, actual) answers).2 =
      stateAfter m.replayStateStepProgram.run
        expected answers := by
  induction answers generalizing actual expected with
  | nil =>
      simpa [stateAfter] using hstate
  | cons answer rest ih =>
      let step := m.replayStateStepProgram.run
      let nextActual := step (actual, answer)
      let nextExpected := step (expected, answer)
      let nextState :=
        if cap < (replayStateBitEncoding m).size nextActual
        then none else nextActual
      have hnext : nextState = none ∨
          nextState = nextExpected := by
        rcases hstate with hnone | heq
        · subst actual
          have hfail : step (none, answer) = none := by
            simp [step, replayStateStepProgram_run,
              replayStateStep]
          left
          simp [nextState, nextActual, hfail]
        · subst actual
          by_cases hlarge :
              cap < (replayStateBitEncoding m).size
                (step (expected, answer))
          · left
            simp [nextState, nextActual, hlarge]
          · right
            simp [nextState, nextActual, nextExpected,
              hlarge]
      have htail := ih nextState nextExpected hnext
      have hround :
          (cappedThreadStep (replayStateBitEncoding m)
            bitstringEncoding m.replayStateStepProgram none).run
            ((cap, actual), answer) =
          (cap, nextState) := by
        simpa only [nextState, nextActual, step] using
          cappedThreadStep_run (replayStateBitEncoding m)
            bitstringEncoding m.replayStateStepProgram
            none actual cap answer
      change
        (stateAfter
          (cappedThreadStep (replayStateBitEncoding m)
            bitstringEncoding m.replayStateStepProgram none).run
          ((cappedThreadStep (replayStateBitEncoding m)
            bitstringEncoding m.replayStateStepProgram none).run
            ((cap, actual), answer)) rest).2 = none ∨
        (stateAfter
          (cappedThreadStep (replayStateBitEncoding m)
            bitstringEncoding m.replayStateStepProgram none).run
          ((cappedThreadStep (replayStateBitEncoding m)
            bitstringEncoding m.replayStateStepProgram none).run
            ((cap, actual), answer)) rest).2 =
          stateAfter m.replayStateStepProgram.run
            nextExpected rest
      rw [hround]
      exact htail

/-- A present capped fold output is the exact semantic replay state. -/
theorem replayCappedFoldProgram_live_sound
    (m : OracleTM2)
    (cap fuel : ℕ) (cfg : m.Cfg)
    (answers : List (List Bool))
    (middle : ℕ × m.Cfg)
    (hresult :
      (m.replayCappedFoldProgram.run
        ((cap, some (fuel, cfg)), answers)).2 =
          some middle) :
    (m.replayAnswers fuel cfg answers).map
      (fun next => (fuel, next)) = some middle := by
  have hsound := cappedReplayState_sound m cap
    (some (fuel, cfg)) (some (fuel, cfg)) answers
    (Or.inr rfl)
  rw [← foldWords_eq_stateAfter] at hsound
  change
    (m.replayCappedFoldProgram.run
      ((cap, some (fuel, cfg)), answers)).2 = none ∨
    (m.replayCappedFoldProgram.run
      ((cap, some (fuel, cfg)), answers)).2 =
        stateAfter m.replayStateStepProgram.run
          (some (fuel, cfg)) answers at hsound
  rcases hsound with hnone | heq
  · rw [hresult] at hnone
    cases hnone
  · rw [hresult] at heq
    have hstep : m.replayStateStepProgram.run =
        (fun pair => m.replayStateStep pair.1 pair.2) := by
      funext pair
      exact m.replayStateStepProgram_run pair.1 pair.2
    rw [hstep, m.replayStateStep_stateAfter] at heq
    exact heq.symm

/-- A live source-paid replay state always comes from the exact semantic
replay, for every well-typed answer history. -/
theorem replaySourceProgram_live_sound
    (m : OracleTM2)
    (fuel : ℕ) (input : List Bool)
    (answers : List (List Bool))
    (middle : ℕ × m.Cfg)
    (hresult : m.replaySourceProgram.run
      ((fuel, input), answers) = some middle) :
    (m.replayAnswers fuel (m.initial input) answers).map
      (fun next => (fuel, next)) = some middle := by
  rw [m.replaySourceProgram_run] at hresult
  exact m.replayCappedFoldProgram_live_sound
    _ fuel (m.initial input) answers middle hresult

/-- A uniformly promise-safe oracle machine cannot emit an invalid query
from a live capped replay state, even on an arbitrary answer history. -/
theorem replayNextRawQueryProgram_valid
    (m : OracleTM2) (P : PromiseProblem)
    (fuelFunction : List Bool → ℕ)
    (safe : m.UniformQueryPromise P fuelFunction)
    (input : List Bool) (answers : List (List Bool))
    (query : List Bool)
    (hquery : m.replayNextRawQueryProgram.run
      ((fuelFunction input, input), answers) = some query) :
    P.valid query := by
  rw [m.replayNextRawQueryProgram_run] at hquery
  cases hstate : m.replaySourceProgram.run
      ((fuelFunction input, input), answers) with
  | none =>
      simp [hstate] at hquery
  | some middle =>
      rcases middle with ⟨scanFuel, cfg⟩
      have hsound := m.replaySourceProgram_live_sound
        (fuelFunction input) input answers (scanFuel, cfg) hstate
      cases hreplay : m.replayAnswers (fuelFunction input)
          (m.initial input) answers with
      | none =>
          simp [hreplay] at hsound
      | some replayCfg =>
          simp only [hreplay, Option.map_some] at hsound
          cases hsound
          simp only [hstate, Option.bind_some] at hquery
          cases hnext : m.queryAtFuel (fuelFunction input)
              cfg with
          | none =>
              simp [hnext] at hquery
          | some entry =>
              rcases entry with ⟨word, before, next⟩
              simp only [hnext, Option.map_some,
                Option.some.injEq] at hquery
              subst query
              exact safe input answers cfg word before next
                hreplay hnext

end PlanarHom.Complexity.OracleTM2
