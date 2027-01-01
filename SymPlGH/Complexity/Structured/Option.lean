module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.OptionDefault

/-!
# Structured option primitives

Registration of encoded option defaulting at the proof-carrying structured
program interface.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Return a present encoded value, or one fixed default value when absent. -/
noncomputable def optionGetD
    {α : Type}
    (encoding : BitEncoding α)
    (default : α) :
    Program (Option α) α
      (optionBitEncoding encoding)
      encoding where
  run := TM2OptionDefault.getD default
  outputSize :=
    TM2OptionDefault.getD_polynomialOutputSize
      encoding default
  polytime :=
    TM2OptionDefault.getD_polytime
      encoding default

/-- The program returns the present value of an option, or the default. -/
@[simp]
theorem optionGetD_run
    {α : Type}
    (encoding : BitEncoding α)
    (default : α)
    (value : Option α) :
    (optionGetD encoding default).run value =
      value.getD default :=
  rfl

end SymPlGH.Complexity.Structured
