module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.LazyBranchDispatch

/-!
# A lazy conditional from one finite TM2 layout

This bridge packages a machine whose dispatch label has already been
implemented. Setup must place the public input and Boolean choice in
the machine's finite control and stacks. The selected continuation
must produce the encoded answer. Its run bound pays for setup, one
dispatch step, and only the selected continuation. A common
polynomial majorant supplies the standard structured `Program`
certificate. No arbitrary pair of programs is combined here.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open Turing
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2Run
open SymPlGH.Complexity.TM2LazyBranch

/-- A supplied shared-layout TM2 branch becomes a structured
conditional program. The setup and selected-branch runs are exact
machine obligations, while output size is an explicit representation
obligation. The inactive continuation has no run hypothesis. -/
noncomputable def lazyConditionalFromMachine
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (condition : Input → Bool)
    (whenTrue whenFalse : Input → Output)
    (hsize : PolynomialOutputSize
      inputEncoding outputEncoding
      (fun input => if condition input then
        whenTrue input else whenFalse input))
    (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
    (outputAlphabet : tm.Γ tm.k₁ ≃ Bool)
    (dispatchLabel trueLabel falseLabel : tm.Λ)
    (test : tm.σ → Bool)
    (hprogram : tm.m dispatchLabel =
      .branch test
        (.goto fun _ => trueLabel)
        (.goto fun _ => falseLabel))
    (dispatchState : Input → tm.σ)
    (dispatchContents : Input →
      ∀ stack, List (tm.Γ stack))
    (hcondition : ∀ input,
      test (dispatchState input) = condition input)
    (setupTime trueTime falseTime : Polynomial ℕ)
    (hsetup : ∀ input,
      StateTransition.EvalsToInTime tm.step
        (Turing.initList tm
          ((inputEncoding.encode input).map
            inputAlphabet.invFun))
        (some
          { l := some dispatchLabel,
            var := dispatchState input,
            stk := dispatchContents input })
        (setupTime.eval
          (inputEncoding.size input)))
    (hselected : ∀ input,
      StateTransition.EvalsToInTime tm.step
        { l := some
            (if condition input then
              trueLabel else falseLabel),
          var := dispatchState input,
          stk := dispatchContents input }
        (some (Turing.haltList tm
          ((outputEncoding.encode
            (if condition input then
              whenTrue input else whenFalse input)).map
              outputAlphabet.invFun)))
        (if condition input then
          trueTime.eval (inputEncoding.size input)
        else falseTime.eval
          (inputEncoding.size input))) :
    Program Input Output
      inputEncoding outputEncoding where
  run := fun input =>
    if condition input then whenTrue input
    else whenFalse input
  outputSize := hsize
  polytime := by
    refine ⟨{
      tm := tm
      inputAlphabet := inputAlphabet
      outputAlphabet := outputAlphabet
      time := setupTime + trueTime + falseTime + 1
      outputsFun := ?_
    }⟩
    intro input
    let size := inputEncoding.size input
    let selectedTime :=
      if condition input then trueTime.eval size
      else falseTime.eval size
    let finish := Turing.haltList tm
      ((outputEncoding.encode
        (if condition input then whenTrue input
          else whenFalse input)).map
        outputAlphabet.invFun)
    have hbranch : StateTransition.EvalsToInTime
        tm.step
        { l := some dispatchLabel,
          var := dispatchState input,
          stk := dispatchContents input }
        (some finish) (selectedTime + 1) := by
      apply dispatchThenSelected tm
        dispatchLabel trueLabel falseLabel test
        hprogram (dispatchState input)
        (dispatchContents input) finish selectedTime
      simpa only [hcondition input] using
        hselected input
    have hrun := StateTransition.EvalsToInTime.trans
      tm.step (setupTime.eval size)
      (selectedTime + 1)
      (Turing.initList tm
        ((inputEncoding.encode input).map
          inputAlphabet.invFun))
      { l := some dispatchLabel,
        var := dispatchState input,
        stk := dispatchContents input }
      (some finish) (hsetup input) hbranch
    have hbound :
        selectedTime + 1 + setupTime.eval size ≤
          (setupTime + trueTime + falseTime + 1).eval
            size := by
      dsimp only [selectedTime]
      cases hc : condition input with
      | false =>
        simp [hc, Polynomial.eval_add] at *
        omega
      | true =>
        simp [hc, Polynomial.eval_add] at *
        omega
    exact SymPlGH.Complexity.TM2Run.EvalsToInTime.mono
      hrun hbound

/-- The lazy conditional built from a machine computes the selected branch. -/
@[simp] theorem lazyConditionalFromMachine_run
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (condition : Input → Bool)
    (whenTrue whenFalse : Input → Output)
    (hsize : PolynomialOutputSize
      inputEncoding outputEncoding
      (fun input => if condition input then
        whenTrue input else whenFalse input))
    (tm : Turing.FinTM2)
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool)
    (outputAlphabet : tm.Γ tm.k₁ ≃ Bool)
    (dispatchLabel trueLabel falseLabel : tm.Λ)
    (test : tm.σ → Bool)
    (hprogram : tm.m dispatchLabel =
      .branch test
        (.goto fun _ => trueLabel)
        (.goto fun _ => falseLabel))
    (dispatchState : Input → tm.σ)
    (dispatchContents : Input →
      ∀ stack, List (tm.Γ stack))
    (hcondition : ∀ input,
      test (dispatchState input) = condition input)
    (setupTime trueTime falseTime : Polynomial ℕ)
    (hsetup : ∀ input,
      StateTransition.EvalsToInTime tm.step
        (Turing.initList tm
          ((inputEncoding.encode input).map
            inputAlphabet.invFun))
        (some
          { l := some dispatchLabel,
            var := dispatchState input,
            stk := dispatchContents input })
        (setupTime.eval
          (inputEncoding.size input)))
    (hselected : ∀ input,
      StateTransition.EvalsToInTime tm.step
        { l := some
            (if condition input then
              trueLabel else falseLabel),
          var := dispatchState input,
          stk := dispatchContents input }
        (some (Turing.haltList tm
          ((outputEncoding.encode
            (if condition input then
              whenTrue input else whenFalse input)).map
              outputAlphabet.invFun)))
        (if condition input then
          trueTime.eval (inputEncoding.size input)
        else falseTime.eval
          (inputEncoding.size input)))
    (input : Input) :
    (lazyConditionalFromMachine inputEncoding
      outputEncoding condition whenTrue whenFalse
      hsize tm inputAlphabet outputAlphabet
      dispatchLabel trueLabel falseLabel test
      hprogram dispatchState dispatchContents
      hcondition setupTime trueTime falseTime
      hsetup hselected).run input =
      if condition input then whenTrue input
      else whenFalse input := by
  rfl

/-- Data needed to assemble one shared-layout lazy conditional. The
two selected-run cases are machine proofs; this structure does not
accept an opaque function as a branch implementation. -/
structure LazyConditionalMachine
    {Input Output : Type}
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (condition : Input → Bool)
    (whenTrue whenFalse : Input → Output) where
  outputSize : PolynomialOutputSize
    inputEncoding outputEncoding
      (fun input => if condition input then
        whenTrue input else whenFalse input)
  tm : Turing.FinTM2
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool
  dispatchLabel : tm.Λ
  trueLabel : tm.Λ
  falseLabel : tm.Λ
  test : tm.σ → Bool
  programAtDispatch : tm.m dispatchLabel =
    .branch test
      (.goto fun _ => trueLabel)
      (.goto fun _ => falseLabel)
  dispatchState : Input → tm.σ
  dispatchContents : Input →
    ∀ stack, List (tm.Γ stack)
  conditionAtDispatch : ∀ input,
    test (dispatchState input) = condition input
  setupTime : Polynomial ℕ
  trueTime : Polynomial ℕ
  falseTime : Polynomial ℕ
  setup : ∀ input,
    StateTransition.EvalsToInTime tm.step
      (Turing.initList tm
        ((inputEncoding.encode input).map
          inputAlphabet.invFun))
      (some
        { l := some dispatchLabel,
          var := dispatchState input,
          stk := dispatchContents input })
      (setupTime.eval
        (inputEncoding.size input))
  selected : ∀ input,
    StateTransition.EvalsToInTime tm.step
      { l := some
          (if condition input then
            trueLabel else falseLabel),
        var := dispatchState input,
        stk := dispatchContents input }
      (some (Turing.haltList tm
        ((outputEncoding.encode
          (if condition input then
            whenTrue input else whenFalse input)).map
            outputAlphabet.invFun)))
      (if condition input then
        trueTime.eval (inputEncoding.size input)
      else falseTime.eval
        (inputEncoding.size input))

/-- Register the shared machine as a structured conditional
program after its setup and selected-run obligations are proved. -/
noncomputable def LazyConditionalMachine.toProgram
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {condition : Input → Bool}
    {whenTrue whenFalse : Input → Output}
    (machine : LazyConditionalMachine
      inputEncoding outputEncoding condition
      whenTrue whenFalse) :
    Program Input Output
      inputEncoding outputEncoding :=
  lazyConditionalFromMachine inputEncoding
    outputEncoding condition whenTrue whenFalse
    machine.outputSize machine.tm
    machine.inputAlphabet machine.outputAlphabet
    machine.dispatchLabel machine.trueLabel
    machine.falseLabel machine.test
    machine.programAtDispatch
    machine.dispatchState machine.dispatchContents
    machine.conditionAtDispatch
    machine.setupTime machine.trueTime
    machine.falseTime machine.setup machine.selected

/-- The program of a lazy conditional machine runs the true branch when the condition holds and the
    false branch otherwise. -/
@[simp] theorem LazyConditionalMachine.toProgram_run
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    {condition : Input → Bool}
    {whenTrue whenFalse : Input → Output}
    (machine : LazyConditionalMachine
      inputEncoding outputEncoding condition
      whenTrue whenFalse)
    (input : Input) :
    machine.toProgram.run input =
      if condition input then whenTrue input
      else whenFalse input :=
  rfl

end SymPlGH.Complexity.Structured
