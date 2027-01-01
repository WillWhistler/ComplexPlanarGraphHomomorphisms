module

public import SymPlGH.Complexity.TM2.ThreadedListFold.Definition

/-!
# Stack representation for threaded framed-list folds

These lemmas expose the caller/client stack invariant used by the local
transition audit.  The client is treated only through its standard initial
and halted stack families; none of its private work stacks is inspected.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2ThreadedListFold

open Turing

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

variable (witness :
  StepWitness stateEncoding entryEncoding step)

/-! ## External/client alphabet round trips -/

/-- The client input symbols of the empty word are empty. -/
@[simp]
theorem inputSymbols_nil :
    inputSymbols witness [] = [] :=
  rfl

/-- The client input symbols of `b :: w` are the symbol of `b` followed by those of `w`. -/
@[simp]
theorem inputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    inputSymbols witness (bit :: bits) =
      witness.inputAlphabet.invFun bit ::
        inputSymbols witness bits :=
  rfl

/-- The client output symbols of the empty word are empty. -/
@[simp]
theorem outputSymbols_nil :
    outputSymbols witness [] = [] :=
  rfl

/-- The client output symbols of `b :: w` are the symbol of `b` followed by those of `w`. -/
@[simp]
theorem outputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    outputSymbols witness (bit :: bits) =
      witness.outputAlphabet.invFun bit ::
        outputSymbols witness bits :=
  rfl

/-- Reading the client output symbols of a word back as bits recovers the word. -/
@[simp]
theorem outputAlphabet_outputSymbols
    (bits : List Bool) :
    (outputSymbols witness bits).map
        witness.outputAlphabet =
      bits := by
  simp [outputSymbols]

/-! ## Standard client stack families -/

/-- The client input stack of the initial client stacks holds the input symbols of the word. -/
@[simp]
theorem initInnerStacks_input
    (bits : List Bool) :
    initInnerStacks witness bits
        (inner witness).k₀ =
      inputSymbols witness bits := by
  simp [initInnerStacks, Turing.initList]

/-- The client output stack of the halted client stacks holds the output symbols of the word. -/
@[simp]
theorem haltInnerStacks_output
    (bits : List Bool) :
    haltInnerStacks witness bits
        (inner witness).k₁ =
      outputSymbols witness bits := by
  simp [haltInnerStacks, Turing.haltList]

/-- The initial client stacks are those of the client's initial configuration on the word. -/
theorem initInnerStacks_eq_initList_stacks
    (bits : List Bool) :
    initInnerStacks witness bits =
      (Turing.initList
        (inner witness)
        (inputSymbols witness bits)).stk :=
  rfl

/-- The halted client stacks are those of the client's halting configuration with the word as
    output. -/
theorem haltInnerStacks_eq_haltList_stacks
    (bits : List Bool) :
    haltInnerStacks witness bits =
      (Turing.haltList
        (inner witness)
        (outputSymbols witness bits)).stk :=
  rfl

/-- The initial client stacks on the empty word are empty. -/
@[simp]
theorem initInnerStacks_nil :
    initInnerStacks witness [] =
      emptyInnerStacks witness := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₀
  · subst stack
    simp [initInnerStacks, emptyInnerStacks,
      Turing.initList]
  · simp [initInnerStacks, emptyInnerStacks,
      Turing.initList, hstack]

/-- The halted client stacks with empty output are empty. -/
@[simp]
theorem haltInnerStacks_nil :
    haltInnerStacks witness [] =
      emptyInnerStacks witness := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₁
  · subst stack
    simp [haltInnerStacks, emptyInnerStacks,
      Turing.haltList]
  · simp [haltInnerStacks, emptyInnerStacks,
      Turing.haltList, hstack]

/-- Pushing one bit on the client input stack gives the initial client stacks for the extended
    word. -/
@[simp]
theorem initInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (initInnerStacks witness bits)
        (inner witness).k₀
        (witness.inputAlphabet.invFun bit ::
          inputSymbols witness bits) =
      initInnerStacks witness (bit :: bits) := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₀
  · subst stack
    simp
  · simp [initInnerStacks, Turing.initList,
      hstack]

/-- Replacing the client input stack by the symbols of a word gives the initial client stacks for
    that word. -/
@[simp]
theorem initInnerStacks_update
    (source target : List Bool) :
    Function.update
        (initInnerStacks witness source)
        (inner witness).k₀
        (inputSymbols witness target) =
      initInnerStacks witness target := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₀
  · subst stack
    simp
  · simp [initInnerStacks, Turing.initList,
      hstack]

/-- Pushing two bits on the client input stack gives the initial client stacks for the extended
    word. -/
@[simp]
theorem initInnerStacks_push_two
    (first second : Bool)
    (bits : List Bool) :
    Function.update
        (initInnerStacks witness bits)
        (inner witness).k₀
        (witness.inputAlphabet.invFun first ::
          witness.inputAlphabet.invFun second ::
          inputSymbols witness bits) =
      initInnerStacks witness
        (first :: second :: bits) := by
  simpa using
    initInnerStacks_update witness bits
      (first :: second :: bits)

/-- Popping one bit from the client output stack gives the halted client stacks for the remaining
    word. -/
@[simp]
theorem haltInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (haltInnerStacks witness (bit :: bits))
        (inner witness).k₁
        (outputSymbols witness bits) =
      haltInnerStacks witness bits := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₁
  · subst stack
    simp
  · simp [haltInnerStacks, Turing.haltList,
      hstack]

/-- Setting a stack of the empty client stacks to empty leaves them unchanged. -/
@[simp]
theorem emptyInnerStacks_update_nil
    (stack : (inner witness).K) :
    Function.update
        (emptyInnerStacks witness)
        stack [] =
      emptyInnerStacks witness := by
  funext target
  by_cases htarget : target = stack
  · subst target
    simp [emptyInnerStacks]
  · simp [emptyInnerStacks, htarget]

/-! ## Complete stack-family updates -/

/-- Replacing the `input` stack of the configuration replaces that argument. -/
@[simp]
theorem foldStacks_update_input
    (input replacement stateReverse entryReverse
      output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (foldStacks witness input stateReverse
          entryReverse output innerStacks)
        (.inl .input) replacement =
      foldStacks witness replacement stateReverse
        entryReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [foldStacks]
  | inr stack =>
      simp [foldStacks]

/-- Replacing the `stateReverse` stack of the configuration replaces that argument. -/
@[simp]
theorem foldStacks_update_stateReverse
    (input stateReverse replacement entryReverse
      output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (foldStacks witness input stateReverse
          entryReverse output innerStacks)
        (.inl .stateReverse) replacement =
      foldStacks witness input replacement
        entryReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [foldStacks]
  | inr stack =>
      simp [foldStacks]

/-- Replacing the `entryReverse` stack of the configuration replaces that argument. -/
@[simp]
theorem foldStacks_update_entryReverse
    (input stateReverse entryReverse replacement
      output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (foldStacks witness input stateReverse
          entryReverse output innerStacks)
        (.inl .entryReverse) replacement =
      foldStacks witness input stateReverse
        replacement output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [foldStacks]
  | inr stack =>
      simp [foldStacks]

/-- Replacing the `output` stack of the configuration replaces that argument. -/
@[simp]
theorem foldStacks_update_output
    (input stateReverse entryReverse output
      replacement : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (foldStacks witness input stateReverse
          entryReverse output innerStacks)
        (.inl .output) replacement =
      foldStacks witness input stateReverse
        entryReverse replacement innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [foldStacks]
  | inr stack =>
      simp [foldStacks]

/-- Replacing a client stack of the configuration updates the client stack family. -/
@[simp]
theorem foldStacks_update_inner
    (input stateReverse entryReverse output :
      List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack))
    (stack : (inner witness).K)
    (replacement :
      List ((inner witness).Γ stack)) :
    Function.update
        (foldStacks witness input stateReverse
          entryReverse output innerStacks)
        (.inr stack) replacement =
      foldStacks witness input stateReverse
        entryReverse output
        (Function.update innerStacks
          stack replacement) := by
  funext target
  cases target with
  | inl target =>
      cases target <;> simp [foldStacks]
  | inr target =>
      by_cases htarget : target = stack
      · subst target
        simp [foldStacks]
      · simp [foldStacks, htarget]

end

end SymPlGH.Complexity.TM2ThreadedListFold
