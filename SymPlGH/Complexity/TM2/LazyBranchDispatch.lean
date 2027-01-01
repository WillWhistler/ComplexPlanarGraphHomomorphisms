module

public import SymPlGH.Complexity.TM2.Run

/-!
# One-step lazy TM2 branch dispatch

The TM2 branch instruction chooses one continuation from its finite
control state in a single transition. A bounded run after that step
is charged only for the chosen continuation. This local fact does
not construct a generic conditional structured program; such a
program also needs input and output stack embeddings.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2LazyBranch

open Turing
open SymPlGH.Complexity.TM2Run

/-- The branch label dispatches in one TM2 step to exactly the
selected continuation, leaving the machine state and stacks intact. -/
theorem dispatch_step
    (tm : Turing.FinTM2)
    (label yes no : tm.Λ)
    (test : tm.σ → Bool)
    (hprogram : tm.m label =
      .branch test
        (.goto fun _ => yes)
        (.goto fun _ => no))
    (state : tm.σ)
    (contents : ∀ stack, List (tm.Γ stack)) :
    tm.step
      { l := some label, var := state,
        stk := contents } =
      some
        { l := some (if test state then yes else no),
          var := state, stk := contents } := by
  cases h : test state <;>
    simp [Turing.FinTM2.step, Turing.TM2.step,
      hprogram, Turing.TM2.stepAux, h] <;>
    rfl

/-- A complete run after dispatch costs one step plus the time of
the selected continuation. No run or time bound for the other
continuation is required. -/
def dispatchThenSelected
    (tm : Turing.FinTM2)
    (label yes no : tm.Λ)
    (test : tm.σ → Bool)
    (hprogram : tm.m label =
      .branch test
        (.goto fun _ => yes)
        (.goto fun _ => no))
    (state : tm.σ)
    (contents : ∀ stack, List (tm.Γ stack))
    (finish : tm.Cfg)
    (time : ℕ)
    (run : StateTransition.EvalsToInTime
      tm.step
      { l := some (if test state then yes else no),
        var := state, stk := contents }
      (some finish) time) :
    StateTransition.EvalsToInTime
      tm.step
      { l := some label, var := state,
        stk := contents }
      (some finish) (time + 1) := by
  exact StateTransition.EvalsToInTime.trans
    tm.step 1 time
      { l := some label, var := state,
        stk := contents }
      { l := some (if test state then yes else no),
        var := state, stk := contents }
      (some finish)
      (evalsToInTimeOne tm.step
        (dispatch_step tm label yes no test
          hprogram state contents))
      run

end SymPlGH.Complexity.TM2LazyBranch
