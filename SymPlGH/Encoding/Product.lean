module

public import SymPlGH.Encoding.Basic

/-!
# Sum, option, and product bit encodings

Sums and options use a one-bit constructor tag.  Products use a
self-delimiting encoding of the first component: each of its payload bits is
written as `false, bit`, followed by a single `true` delimiter, after which
the second component is written verbatim.  This gives a simple exact size
formula and does not assume either component encoding is prefix-free.
-/

@[expose] public section

namespace SymPlGH

/-- Canonical empty bitstring encoding of the unit type. -/
def unitBitEncoding : BitEncoding Unit where
  encode _ := []
  decode bits := if bits = [] then some () else none
  decode_encode _ := by simp

/-- The unit value has encoded size zero. -/
@[simp]
theorem unitBitEncoding_size (value : Unit) :
    unitBitEncoding.size value = 0 := by
  cases value
  rfl

/-- One-bit tagged encoding of a disjoint sum. -/
def sumBitEncoding {α β : Type*}
    (first : BitEncoding α) (second : BitEncoding β) :
    BitEncoding (α ⊕ β) where
  encode
    | Sum.inl value => false :: first.encode value
    | Sum.inr value => true :: second.encode value
  decode
    | [] => none
    | false :: bits =>
        match first.decode bits with
        | none => none
        | some value => some (Sum.inl value)
    | true :: bits =>
        match second.decode bits with
        | none => none
        | some value => some (Sum.inr value)
  decode_encode value := by
    cases value with
    | inl value => simp [first.decode_encode]
    | inr value => simp [second.decode_encode]

/-- A left summand has encoded size its size plus one tag bit. -/
@[simp]
theorem sumBitEncoding_size_inl {α β : Type*}
    (first : BitEncoding α) (second : BitEncoding β) (value : α) :
    (sumBitEncoding first second).size (Sum.inl value) =
      first.size value + 1 := by
  change (false :: first.encode value).length =
    (first.encode value).length + 1
  simp

/-- A right summand has encoded size its size plus one tag bit. -/
@[simp]
theorem sumBitEncoding_size_inr {α β : Type*}
    (first : BitEncoding α) (second : BitEncoding β) (value : β) :
    (sumBitEncoding first second).size (Sum.inr value) =
      second.size value + 1 := by
  change (true :: second.encode value).length =
    (second.encode value).length + 1
  simp

/-- One-bit tagged encoding of an optional value. -/
def optionBitEncoding {α : Type*}
    (encoding : BitEncoding α) : BitEncoding (Option α) where
  encode
    | none => [false]
    | some value => true :: encoding.encode value
  decode
    | [false] => some none
    | true :: bits =>
        match encoding.decode bits with
        | none => none
        | some value => some (some value)
    | _ => none
  decode_encode value := by
    cases value with
    | none => rfl
    | some value => simp [encoding.decode_encode]

/-- `none` has encoded size one. -/
@[simp]
theorem optionBitEncoding_size_none {α : Type*}
    (encoding : BitEncoding α) :
    (optionBitEncoding encoding).size none = 1 :=
  rfl

/-- `some a` has encoded size the size of `a` plus one. -/
@[simp]
theorem optionBitEncoding_size_some {α : Type*}
    (encoding : BitEncoding α) (value : α) :
    (optionBitEncoding encoding).size (some value) =
      encoding.size value + 1 := by
  simp [BitEncoding.size, optionBitEncoding, Nat.add_comm]

/-- Self-delimiting frame for the first component of a product.  Each payload
bit is preceded by `false`, and a single `true` terminates the frame. -/
def productFirstFrame : List Bool → List Bool
  | [] => [true]
  | bit :: bits =>
      false :: bit :: productFirstFrame bits

/-- Payload-token prefix of a product's first-component frame, excluding
the final `true` delimiter. -/
def productFirstPayload : List Bool → List Bool
  | [] => []
  | bit :: bits =>
      false :: bit :: productFirstPayload bits

/-- Framing the first field of a concatenation concatenates the framed fields. -/
@[simp]
theorem productFirstPayload_append
    (first second : List Bool) :
    productFirstPayload (first ++ second) =
      productFirstPayload first ++
        productFirstPayload second := by
  induction first with
  | nil =>
      rfl
  | cons bit first induction =>
      simp [productFirstPayload, induction]

/-- A product's first-component frame is its doubled payload prefix followed
by the fixed delimiter. -/
theorem productFirstFrame_eq_payload_append
    (bits : List Bool) :
    productFirstFrame bits =
      productFirstPayload bits ++ [true] := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      simp [productFirstFrame, productFirstPayload,
        induction]

/-- The first payload doubles the length. -/
@[simp]
theorem productFirstPayload_length
    (bits : List Bool) :
    (productFirstPayload bits).length =
      2 * bits.length := by
  induction bits with
  | nil =>
      rfl
  | cons bit bits induction =>
      simp [productFirstPayload, induction]
      omega

def Product.splitFirst : List Bool → Option (List Bool × List Bool)
  | [] => none
  | true :: rest => some ([], rest)
  | false :: bit :: rest => do
      let (first, second) ← Product.splitFirst rest
      pure (bit :: first, second)
  | [false] => none
open Product

theorem splitFirst_productFirstFrame_append
    (first second : List Bool) :
    splitFirst (productFirstFrame first ++ second) =
      some (first, second) := by
  induction first with
  | nil => rfl
  | cons bit bits ih =>
      simp only [productFirstFrame,
        List.cons_append, splitFirst]
      rw [ih]
      rfl

/-- The framed first field of a product has length twice its payload plus one. -/
@[simp]
theorem productFirstFrame_length (bits : List Bool) :
    (productFirstFrame bits).length =
      2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp [productFirstFrame, ih]
      omega

/-- Self-delimiting product encoding with an exact affine length formula. -/
def prodBitEncoding {α β : Type*}
    (first : BitEncoding α) (second : BitEncoding β) :
    BitEncoding (α × β) where
  encode value :=
    productFirstFrame (first.encode value.1) ++
    second.encode value.2
  decode bits :=
    match splitFirst bits with
    | none => none
    | some (firstBits, secondBits) =>
        match first.decode firstBits with
        | none => none
        | some firstValue =>
            match second.decode secondBits with
            | none => none
            | some secondValue => some (firstValue, secondValue)
  decode_encode value := by
    rw [splitFirst_productFirstFrame_append]
    simp [first.decode_encode, second.decode_encode]

/-- Public representation equation for the self-delimiting product format. -/
theorem prodBitEncoding_encode {α β : Type*}
    (first : BitEncoding α) (second : BitEncoding β)
    (value : α × β) :
    (prodBitEncoding first second).encode value =
      productFirstFrame (first.encode value.1) ++
        second.encode value.2 :=
  rfl

/-- Exact product-encoding length. -/
@[simp]
theorem prodBitEncoding_size {α β : Type*}
    (first : BitEncoding α) (second : BitEncoding β)
    (value : α × β) :
    (prodBitEncoding first second).size value =
      2 * first.size value.1 + 1 + second.size value.2 := by
  change
    (productFirstFrame (first.encode value.1) ++
      second.encode value.2).length =
      2 * (first.encode value.1).length + 1 +
        (second.encode value.2).length
  rw [List.length_append,
    productFirstFrame_length]

end SymPlGH
