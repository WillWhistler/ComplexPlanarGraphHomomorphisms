module

public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed map over an encoded option

The constructor tag is read physically. A present payload is run
through the supplied standard-TM2 program; an absent payload yields
`none` without exposing an arbitrary hidden value.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

/-- Map one costed program over a framed optional payload. -/
noncomputable def mapOptionProgram
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program : Program Input Output inputEncoding outputEncoding)
    (default : Input) :
    Program (Option Input) (Option Output)
      (optionBitEncoding inputEncoding)
      (optionBitEncoding outputEncoding) := by
  let I := optionBitEncoding inputEncoding
  let O := optionBitEncoding outputEncoding
  let present : Program (Option Input) (Option Output) I O :=
    (optionSome outputEncoding).comp
      (program.comp (optionGetD inputEncoding default))
  let absent : Program (Option Input) (Option Output) I O :=
    constant I O none
  exact (selectByBool O).comp
    ((optionIsSome inputEncoding).fanout (present.fanout absent))

/-- The program maps the given program over an optional value. -/
@[simp] theorem mapOptionProgram_run
    {Input Output : Type}
    {inputEncoding : BitEncoding Input}
    {outputEncoding : BitEncoding Output}
    (program : Program Input Output inputEncoding outputEncoding)
    (default : Input) (value : Option Input) :
    (mapOptionProgram program default).run value =
      value.map program.run := by
  cases value <;> simp [mapOptionProgram]

end SymPlGH.Complexity.Structured
