module

public import SymPlGH.Complexity.Structured.Basic
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Encoding.Product
public import SymPlGH.Complexity.TM2.WordHead
public import SymPlGH.Complexity.TM2.WordStructural

/-!
# Tagged-option machine primitives for the parity solver

An option word starts with its constructor bit. The standard one-bit
head machine reads that tag. A second standard structural machine
prepends the `some` tag to an arbitrary encoded payload.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Read the constructor tag of a canonically encoded option. -/
noncomputable def optionIsSomeProgram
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

/-- The `isSome` program tests whether an optional value is present. -/
@[simp] theorem optionIsSomeProgram_run
    {α : Type} (encoding : BitEncoding α)
    (value : Option α) :
    (optionIsSomeProgram encoding).run value =
      value.isSome := rfl

/-- Wrap an arbitrary encoded payload in a `some` constructor tag. -/
noncomputable def optionSomeProgram
    {α : Type} (encoding : BitEncoding α) :
    Program α (Option α)
      encoding (optionBitEncoding encoding) where
  run := some
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := encoding.encode)
      (function := (some : α → Option α))
      (raw := TM2WordStructural.prepend_polynomialOutputSize true)
    · intro value
      rfl
    · intro value
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := encoding.encode)
      (function := (some : α → Option α))
      (raw := TM2WordStructural.prepend_polytime true)
    · intro value
      rfl
    · intro value
      rfl

/-- The `some` program wraps a value as present. -/
@[simp] theorem optionSomeProgram_run
    {α : Type} (encoding : BitEncoding α) (value : α) :
    (optionSomeProgram encoding).run value = some value := rfl

end SymPlGH.Algorithm.Pfaffian
