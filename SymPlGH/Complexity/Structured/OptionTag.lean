module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.TM2.WordHead
public import SymPlGH.Encoding.Product

/-!
# Source-paid option constructor test

The option encoding begins with a constructor bit. The standard
two-stack word-head machine reads that bit in linear time, even when the
payload type is infinite and the payload itself is opaque.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity

/-- Test whether an encoded option is present by reading its physical tag. -/
noncomputable def optionIsSome
    {α : Type} (encoding : BitEncoding α) :
    Program (Option α) Bool
      (optionBitEncoding encoding) boolBitEncoding where
  run := Option.isSome
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := (optionBitEncoding encoding).encode)
      (function := Option.isSome)
      (raw := TM2WordHead.head_polynomialOutputSize)
    · intro value
      rfl
    · intro value
      cases value <;> rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := (optionBitEncoding encoding).encode)
      (function := Option.isSome)
      (raw := TM2WordHead.head_polytime)
    · intro value
      rfl
    · intro value
      cases value <;> rfl

/-- The program decides whether an optional value is present. -/
@[simp] theorem optionIsSome_run
    {α : Type} (encoding : BitEncoding α)
    (value : Option α) :
    (optionIsSome encoding).run value =
      value.isSome := rfl

end SymPlGH.Complexity.Structured
