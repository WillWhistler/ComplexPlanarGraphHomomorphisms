module

public import SymPlGH.Encoding.Product

/-!
# Bit encoding of dependent pairs

The first field is framed using the product encoding. Its decoded
value selects the encoder for the dependent second field. This is the
primitive needed for finite numeric structures whose table index types
depend on stored counts.
-/

@[expose] public section

namespace SymPlGH

universe u v

/-- A self-delimiting encoding of a dependent pair. -/
def sigmaBitEncoding {α : Type u} {β : α → Type v}
    (first : BitEncoding α)
    (second : (value : α) → BitEncoding (β value)) :
    BitEncoding (Σ value, β value) where
  encode pair :=
    (prodBitEncoding first bitstringEncoding).encode
      (pair.1, (second pair.1).encode pair.2)
  decode bits :=
    match (prodBitEncoding first bitstringEncoding).decode bits with
    | none => none
    | some (value, payload) =>
        match (second value).decode payload with
        | none => none
        | some dependent => some ⟨value, dependent⟩
  decode_encode pair := by
    rcases pair with ⟨value, dependent⟩
    rw [(prodBitEncoding first bitstringEncoding).decode_encode]
    dsimp
    rw [(second value).decode_encode]

/-- The encoded size of a dependent pair is the framed size of the first field plus the size of the
    second. -/
@[simp]
theorem sigmaBitEncoding_size {α : Type u} {β : α → Type v}
    (first : BitEncoding α)
    (second : (value : α) → BitEncoding (β value))
    (pair : Σ value, β value) :
    (sigmaBitEncoding first second).size pair =
      2 * first.size pair.1 + 1 +
        (second pair.1).size pair.2 := by
  change (prodBitEncoding first bitstringEncoding).size
    (pair.1, (second pair.1).encode pair.2) = _
  rw [prodBitEncoding_size, bitstringEncoding_size]
  rfl

end SymPlGH
