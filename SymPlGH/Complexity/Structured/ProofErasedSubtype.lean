module

public import SymPlGH.Complexity.Structured.Basic
public import SymPlGH.Encoding.Subtype
public import SymPlGH.Encoding.Product

/-!
# Proof-erased structured programs on subtypes

The subtype predicate is checked mathematically and has no encoded
payload. A standard TM2 for the underlying function therefore also
implements the corresponding restricted input or certified output.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity

namespace Program

/-- Restrict the input of a standard program to a proof-carrying subset.
The source bits are exactly those of the underlying value. -/
noncomputable def restrictInput
    {Input Output : Type} {predicate : Input → Prop}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program : Program Input Output inputEncoding outputEncoding) :
    Program {value : Input // predicate value} Output
      (BitEncoding.restrict inputEncoding predicate)
      outputEncoding where
  run := fun input => program.run input.val
  outputSize := by
    rcases program.outputSize with ⟨constant, exponent, hbound⟩
    exact ⟨constant, exponent, fun input => hbound input.val⟩
  polytime := by
    obtain ⟨witness⟩ := program.polytime
    exact ⟨{ witness with outputsFun := fun input => witness.outputsFun input.val }⟩

/-- The program restricted to a subtype of inputs computes the original program on the underlying
    value. -/
@[simp] theorem restrictInput_run
    {Input Output : Type} {predicate : Input → Prop}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program : Program Input Output inputEncoding outputEncoding)
    (input : {value : Input // predicate value}) :
    (program.restrictInput (predicate := predicate)).run input =
      program.run input.val :=
  rfl

/-- Restrict only the first component of a product input. The framed
product encoder still prints the identical two underlying fields. -/
noncomputable def restrictFirstInput
    {First Second Output : Type} {predicate : First → Prop}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    {outputEncoding : BitEncoding Output}
    (program : Program (First × Second) Output
      (prodBitEncoding firstEncoding secondEncoding) outputEncoding) :
    Program ({value : First // predicate value} × Second) Output
      (prodBitEncoding (BitEncoding.restrict firstEncoding predicate)
        secondEncoding) outputEncoding where
  run := fun input => program.run (input.1.val, input.2)
  outputSize := by
    rcases program.outputSize with ⟨constant, exponent, hbound⟩
    exact ⟨constant, exponent,
      fun input => hbound (input.1.val, input.2)⟩
  polytime := by
    obtain ⟨witness⟩ := program.polytime
    exact ⟨{ witness with
      outputsFun := fun input =>
        witness.outputsFun (input.1.val, input.2) }⟩

/-- The program restricted to a subtype in the first component computes the original program on the
    underlying value. -/
@[simp] theorem restrictFirstInput_run
    {First Second Output : Type} {predicate : First → Prop}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    {outputEncoding : BitEncoding Output}
    (program : Program (First × Second) Output
      (prodBitEncoding firstEncoding secondEncoding) outputEncoding)
    (input : {value : First // predicate value} × Second) :
    (program.restrictFirstInput (predicate := predicate)).run input =
      program.run (input.1.val, input.2) :=
  rfl

/-- Add a proved output predicate without printing the proof. The same
machine and time polynomial implement the certified output function. -/
noncomputable def certifyOutput
    {Input Output : Type} {predicate : Output → Prop}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program : Program Input Output inputEncoding outputEncoding)
    (hcert : ∀ input, predicate (program.run input)) :
    Program Input {value : Output // predicate value}
      inputEncoding (BitEncoding.restrict outputEncoding predicate) where
  run := fun input => ⟨program.run input, hcert input⟩
  outputSize := by
    rcases program.outputSize with ⟨constant, exponent, hbound⟩
    exact ⟨constant, exponent, hbound⟩
  polytime := by
    obtain ⟨witness⟩ := program.polytime
    exact ⟨{ witness with outputsFun := witness.outputsFun }⟩

/-- The output of the certified program has the original program's output as its value. -/
@[simp] theorem certifyOutput_run_val
    {Input Output : Type} {predicate : Output → Prop}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program : Program Input Output inputEncoding outputEncoding)
    (hcert : ∀ input, predicate (program.run input))
    (input : Input) :
    ((program.certifyOutput hcert).run input).val =
      program.run input :=
  rfl

/-- Forget an input certificate at zero bit cost. -/
noncomputable def eraseSubtype
    {Input : Type} (encoding : BitEncoding Input)
    (predicate : Input → Prop) :
    Program {value : Input // predicate value} Input
      (BitEncoding.restrict encoding predicate) encoding :=
  (Program.identity encoding).restrictInput

/-- The program returns the underlying value of a subtype element. -/
@[simp] theorem eraseSubtype_run
    {Input : Type} (encoding : BitEncoding Input)
    (predicate : Input → Prop)
    (input : {value : Input // predicate value}) :
    (eraseSubtype encoding predicate).run input = input.val :=
  rfl

end Program

end SymPlGH.Complexity.Structured
