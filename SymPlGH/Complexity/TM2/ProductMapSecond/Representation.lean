module

public import SymPlGH.Complexity.TM2.ProductMapSecond.Definition

/-!
# Retained-context host stack representation

These equations expose the caller/client boundary without revealing any
private stack or control layout of the supplied client machine.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2ProductMapSecond

open Turing

noncomputable section

variable {Input Output : Type}
variable {inputEncoding : BitEncoding Input}
variable {outputEncoding : BitEncoding Output}
variable {function : Input → Output}

variable (witness :
  ClientWitness inputEncoding outputEncoding function)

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

/-- Syntactic companion for goals in which the inverse equivalence is
printed as the coercion of `Equiv.symm`. -/
@[simp]
theorem initInnerStacks_push_symm
    (bit : Bool) (bits : List Bool) :
    Function.update
        (initInnerStacks witness bits)
        (inner witness).k₀
        (witness.inputAlphabet.symm bit ::
          inputSymbols witness bits) =
      initInnerStacks witness (bit :: bits) := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₀
  · subst stack
    simp
  · simp [initInnerStacks, Turing.initList,
      hstack]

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

/-! ## Complete stack updates -/

/-- Replacing the `input` stack of the configuration replaces that argument. -/
@[simp]
theorem productStacks_update_input
    (input replacement contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (productStacks witness input contextReverse
          argumentReverse resultReverse output innerStacks)
        (.inl .input) replacement =
      productStacks witness replacement contextReverse
        argumentReverse resultReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [productStacks]
  | inr stack =>
      simp [productStacks]

/-- Replacing the `contextReverse` stack of the configuration replaces that argument. -/
@[simp]
theorem productStacks_update_contextReverse
    (input contextReverse replacement argumentReverse
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (productStacks witness input contextReverse
          argumentReverse resultReverse output innerStacks)
        (.inl .contextReverse) replacement =
      productStacks witness input replacement
        argumentReverse resultReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [productStacks]
  | inr stack =>
      simp [productStacks]

/-- Replacing the `argumentReverse` stack of the configuration replaces that argument. -/
@[simp]
theorem productStacks_update_argumentReverse
    (input contextReverse argumentReverse replacement
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (productStacks witness input contextReverse
          argumentReverse resultReverse output innerStacks)
        (.inl .argumentReverse) replacement =
      productStacks witness input contextReverse
        replacement resultReverse output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [productStacks]
  | inr stack =>
      simp [productStacks]

/-- Replacing the `resultReverse` stack of the configuration replaces that argument. -/
@[simp]
theorem productStacks_update_resultReverse
    (input contextReverse argumentReverse resultReverse
      replacement output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (productStacks witness input contextReverse
          argumentReverse resultReverse output innerStacks)
        (.inl .resultReverse) replacement =
      productStacks witness input contextReverse
        argumentReverse replacement output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [productStacks]
  | inr stack =>
      simp [productStacks]

/-- Replacing the `output` stack of the configuration replaces that argument. -/
@[simp]
theorem productStacks_update_output
    (input contextReverse argumentReverse resultReverse
      output replacement : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (productStacks witness input contextReverse
          argumentReverse resultReverse output innerStacks)
        (.inl .output) replacement =
      productStacks witness input contextReverse
        argumentReverse resultReverse replacement innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [productStacks]
  | inr stack =>
      simp [productStacks]

/-- Replacing a client stack of the configuration updates the client stack family. -/
@[simp]
theorem productStacks_update_inner
    (input contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack))
    (stack : (inner witness).K)
    (replacement :
      List ((inner witness).Γ stack)) :
    Function.update
        (productStacks witness input contextReverse
          argumentReverse resultReverse output innerStacks)
        (.inr stack) replacement =
      productStacks witness input contextReverse
        argumentReverse resultReverse output
        (Function.update innerStacks
          stack replacement) := by
  funext target
  cases target with
  | inl target =>
      rw [Function.update_of_ne]
      · cases target <;> rfl
      · intro equality
        cases equality
  | inr target =>
      by_cases htarget : target = stack
      · subst target
        simp only [Function.update_self,
          productStacks]
      · rw [Function.update_of_ne]
        · simp [productStacks, htarget]
        · intro equality
          exact htarget (Sum.inr.inj equality)

/-! ## Subroutine-layout bridge -/

/-- The host stacks are the caller stacks combined with the client stacks. -/
theorem productStacks_eq_liftStacks
    (input contextReverse argumentReverse
      resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    productStacks witness input contextReverse
        argumentReverse resultReverse output innerStacks =
      TM2Subroutine.liftStacks
        (inner witness) outerAlphabet
        (callerStacks input contextReverse
          argumentReverse resultReverse output)
        innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

/-! ## Public initial configuration -/

/-- The initial configuration on a word has that word on the input stack and all other stacks
    empty. -/
theorem initList_eq_cfg
    (bits : List Bool) :
    Turing.initList (machine witness) bits =
      cfg witness (.inl .contextToken) none
        bits [] [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness) := by
  unfold Turing.initList cfg
  congr 1
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

end

end SymPlGH.Complexity.TM2ProductMapSecond
