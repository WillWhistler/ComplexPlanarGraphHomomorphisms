module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.TM2.WordStructural
public import SymPlGH.Encoding.Product

/-!
# Source-paid sum constructors

The sum encoding uses a one-bit tag followed by its payload. A fixed-bit
prepend machine implements either constructor without inspecting the payload.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity

/-- Prepend the left-constructor bit to an opaque encoded value. -/
noncomputable def sumInl
    {α β : Type} (first : BitEncoding α)
    (second : BitEncoding β) :
    Program α (α ⊕ β) first (sumBitEncoding first second) where
  run := Sum.inl
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := first.encode)
      (function := Sum.inl)
      (raw := TM2WordStructural.prepend_polynomialOutputSize false)
    · intro _
      rfl
    · intro _
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := first.encode)
      (function := Sum.inl)
      (raw := TM2WordStructural.prepend_polytime false)
    · intro _
      rfl
    · intro _
      rfl

/-- Prepend the right-constructor bit to an opaque encoded value. -/
noncomputable def sumInr
    {α β : Type} (first : BitEncoding α)
    (second : BitEncoding β) :
    Program β (α ⊕ β) second (sumBitEncoding first second) where
  run := Sum.inr
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := second.encode)
      (function := Sum.inr)
      (raw := TM2WordStructural.prepend_polynomialOutputSize true)
    · intro _
      rfl
    · intro _
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := second.encode)
      (function := Sum.inr)
      (raw := TM2WordStructural.prepend_polytime true)
    · intro _
      rfl
    · intro _
      rfl

/-- The program injects its input into the left summand. -/
@[simp] theorem sumInl_run
    {α β : Type} (first : BitEncoding α)
    (second : BitEncoding β) (value : α) :
    (sumInl first second).run value = Sum.inl value := rfl

/-- The program injects its input into the right summand. -/
@[simp] theorem sumInr_run
    {α β : Type} (first : BitEncoding α)
    (second : BitEncoding β) (value : β) :
    (sumInr first second).run value = Sum.inr value := rfl

end SymPlGH.Complexity.Structured
