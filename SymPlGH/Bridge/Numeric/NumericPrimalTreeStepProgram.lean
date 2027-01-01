module

public import SymPlGH.Bridge.Numeric.NumericPrimalEndpointRowProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import Mathlib.Tactic

/-!
# One physical primal-tree growth step

The state retains the directed endpoint row, the reached vertex IDs
and the selected `(child ID, parent dart)` records. A successful
first-crossing scan adds exactly one previously unreached child.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_numericPrimalTreeStepProgram := natBitEncoding
abbrev LN_numericPrimalTreeStepProgram := listBitEncoding N_numericPrimalTreeStepProgram
abbrev NumericPrimalTreeStepProgram.Edge := prodBitEncoding N_numericPrimalTreeStepProgram N_numericPrimalTreeStepProgram
open NumericPrimalTreeStepProgram
abbrev NumericPrimalTreeStepProgram.Edges := listBitEncoding Edge
abbrev NumericPrimalTreeStepProgram.Tail := prodBitEncoding LN_numericPrimalTreeStepProgram Edges
abbrev NumericPrimalTreeStepProgram.State := prodBitEncoding Edges Tail
abbrev NumericPrimalTreeStepProgram.Indexed := prodBitEncoding N_numericPrimalTreeStepProgram Edge
abbrev NumericPrimalTreeStepProgram.StepInput := stepInputEncoding State unitBitEncoding

/-- The numeric state used by the deterministic primal-tree scan. -/
abbrev NumericPrimalTreeState :=
  List (ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))

/-- Apply the first crossing, recording one fresh child and its
selected physical dart. An exhausted scan leaves the state intact. -/
noncomputable def numericPrimalTreeStep
    (input : NumericPrimalTreeState × Unit) :
    NumericPrimalTreeState :=
  let state := input.1
  match numericPrimalFirstCrossingProgram.run
      (state.1, state.2.1) with
  | none => state
  | some (dart, endpoints) =>
      (state.1,
        (state.2.1 ++ [endpoints.2],
          state.2.2 ++ [(endpoints.2, dart)]))

/-- Standard-TM2 implementation of one guarded growth step. -/
noncomputable def numericPrimalTreeStepProgram :
    Program (NumericPrimalTreeState × Unit)
      NumericPrimalTreeState StepInput State := by
  let state : Program _ _ StepInput State :=
    projectFirst State unitBitEncoding
  let endpoints : Program _ _ StepInput Edges :=
    (projectFirst Edges Tail).comp state
  let tail : Program _ _ StepInput Tail :=
    (projectSecond Edges Tail).comp state
  let reached : Program _ _ StepInput LN_numericPrimalTreeStepProgram :=
    (projectFirst LN_numericPrimalTreeStepProgram Edges).comp tail
  let selected : Program _ _ StepInput Edges :=
    (projectSecond LN_numericPrimalTreeStepProgram Edges).comp tail
  let found : Program _ _ StepInput
      (optionBitEncoding Indexed) :=
    numericPrimalFirstCrossingProgram.comp
      (endpoints.fanout reached)
  let present := (optionIsSome Indexed).comp found
  let choice := (optionGetD Indexed (0, (0, 0))).comp found
  let dart := (projectFirst N_numericPrimalTreeStepProgram Edge).comp choice
  let child := (projectSecond N_numericPrimalTreeStepProgram N_numericPrimalTreeStepProgram).comp
    ((projectSecond N_numericPrimalTreeStepProgram Edge).comp choice)
  let reachedNext := (appendFramedList N_numericPrimalTreeStepProgram).comp
    (reached.fanout ((singletonFramedList N_numericPrimalTreeStepProgram).comp child))
  let selectedNext := (appendFramedList Edge).comp
    (selected.fanout
      ((singletonFramedList Edge).comp (child.fanout dart)))
  let next := endpoints.fanout
    (reachedNext.fanout selectedNext)
  exact ((selectByBool State).comp
    (present.fanout (next.fanout state))).transport
      numericPrimalTreeStep (by
        intro input
        rcases input with ⟨⟨endpointValues, reachedValues, selectedValues⟩, marker⟩
        cases h : numericPrimalFirstCrossingProgram.run
            (endpointValues, reachedValues) with
        | none =>
            have hp : present.run
                ((endpointValues, reachedValues, selectedValues), marker) = false := by
              change (numericPrimalFirstCrossingProgram.run
                (endpointValues, reachedValues)).isSome = false
              simp only [h, Option.isSome_none]
            simp only [Program.comp_run, Program.fanout_run,
              selectByBool_run, hp, Bool.false_eq_true,
              ↓reduceIte, numericPrimalTreeStep, h]
            rfl
        | some item =>
            rcases item with ⟨dartID, parentID, childID⟩
            have hp : present.run
                ((endpointValues, reachedValues, selectedValues), marker) = true := by
              change (numericPrimalFirstCrossingProgram.run
                (endpointValues, reachedValues)).isSome = true
              simp only [h, Option.isSome_some]
            simp only [Program.comp_run, Program.fanout_run,
              selectByBool_run, hp, ↓reduceIte,
              numericPrimalTreeStep, h]
            simp only [next, reachedNext, selectedNext,
              Program.fanout_run, Program.comp_run,
              appendFramedList_run, singletonFramedList_run,
              projectFirst_run, projectSecond_run,
              child, dart, choice, found, endpoints, reached,
              selected, tail, state, h]
            rfl)

/-- `numericPrimalTreeStepProgram` computes `numericPrimalTreeStep`. -/
@[simp] theorem numericPrimalTreeStepProgram_run
    (state : NumericPrimalTreeState) (marker : Unit) :
    numericPrimalTreeStepProgram.run (state, marker) =
      numericPrimalTreeStep (state, marker) := rfl

/-- One step keeps the physical directed-dart row fixed. -/
theorem numericPrimalTreeStep_endpoints
    (state : NumericPrimalTreeState) (marker : Unit) :
    (numericPrimalTreeStep (state, marker)).1 = state.1 := by
  cases h : numericPrimalFirstCrossingProgram.run
      (state.1, state.2.1) with
  | none => simp only [numericPrimalTreeStep, h]
  | some item =>
      rcases item with ⟨dart, before, child⟩
      simp only [numericPrimalTreeStep, h]

end SymPlGH.Bridge
