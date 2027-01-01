module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.BooleanSelect

/-!
# Structured Boolean selection

Proof-carrying registration of the generic opaque Boolean selector. This is
the branch-join primitive for structured programs whose two candidate
outputs have already been computed.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Select the first candidate when the Boolean is true and the second
candidate when it is false. -/
noncomputable def selectByBool
    {α : Type}
    (encoding : BitEncoding α) :
    Program
      (Bool × (α × α)) α
      (prodBitEncoding boolBitEncoding
        (prodBitEncoding encoding encoding))
      encoding where
  run := TM2BooleanSelect.select
  outputSize :=
    TM2BooleanSelect.select_polynomialOutputSize
      encoding
  polytime :=
    TM2BooleanSelect.select_polytime encoding

/-- The selector returns the first candidate when the condition is true and the second otherwise. -/
@[simp]
theorem selectByBool_run
    {α : Type}
    (encoding : BitEncoding α)
    (condition : Bool)
    (whenTrue whenFalse : α) :
    (selectByBool encoding).run
        (condition, (whenTrue, whenFalse)) =
      if condition then whenTrue else whenFalse :=
  rfl

end SymPlGH.Complexity.Structured
