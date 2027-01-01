module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.TM2.WordStructural
public import SymPlGH.Encoding.Product

/-!
# Source-paid optional-value constructor

The canonical option encoding prefixes a present value with one
`true` bit. The standard fixed-bit prepend machine therefore gives
an exact, generic `some` constructor for opaque encoded payloads.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity

/-- Wrap an encoded value in `some` by prepending the constructor bit.
The payload is copied literally and its type need not be finite. -/
noncomputable def optionSome
    {α : Type} (encoding : BitEncoding α) :
    Program α (Option α)
      encoding (optionBitEncoding encoding) where
  run := Option.some
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := encoding.encode)
      (function := Option.some)
      (raw := TM2WordStructural.prepend_polynomialOutputSize true)
    · intro _
      rfl
    · intro _
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := encoding.encode)
      (function := Option.some)
      (raw := TM2WordStructural.prepend_polytime true)
    · intro _
      rfl
    · intro _
      rfl

/-- The program wraps its input in `some`. -/
@[simp] theorem optionSome_run
    {α : Type} (encoding : BitEncoding α) (value : α) :
    (optionSome encoding).run value = some value := rfl

end SymPlGH.Complexity.Structured
