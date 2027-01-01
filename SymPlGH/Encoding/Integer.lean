module

public import SymPlGH.Encoding.Basic

/-!
# Signed-integer encoding

A canonical sign-and-magnitude-style Boolean encoding for Lean integers.
The natural payload uses mathlib's binary natural-number encoding. For a
negative integer `Int.negSucc n`, the payload is `n`, so the leading bit
distinguishes the two integer constructors without redundancy.
-/

@[expose] public section

namespace SymPlGH

/-- Encode an integer by a constructor bit followed by a binary natural
payload: `false` for `Int.ofNat` and `true` for `Int.negSucc`. -/
def intBitEncoding : BitEncoding ℤ where
  encode
    | Int.ofNat value => false :: Computability.encodeNat value
    | Int.negSucc value => true :: Computability.encodeNat value
  decode
    | [] => none
    | false :: bits => some (Int.ofNat (Computability.decodeNat bits))
    | true :: bits => some (Int.negSucc (Computability.decodeNat bits))
  decode_encode value := by
    cases value <;> simp

/-- The nonnegative integer `value` is encoded as `false` followed by the encoding of `value`. -/
@[simp]
theorem intBitEncoding_encode_ofNat (value : ℕ) :
    intBitEncoding.encode (Int.ofNat value) =
      false :: Computability.encodeNat value :=
  rfl

/-- The integer `-(value + 1)` is encoded as `true` followed by the encoding of `value`. -/
@[simp]
theorem intBitEncoding_encode_negSucc (value : ℕ) :
    intBitEncoding.encode (Int.negSucc value) =
      true :: Computability.encodeNat value :=
  rfl

/-- A nonnegative integer has encoded size the length of the binary code of its value plus one. -/
@[simp]
theorem intBitEncoding_size_ofNat (value : ℕ) :
    intBitEncoding.size (Int.ofNat value) =
      (Computability.encodeNat value).length + 1 :=
  rfl

/-- A negative integer `-(n + 1)` has encoded size the length of the binary code of `n` plus one. -/
@[simp]
theorem intBitEncoding_size_negSucc (value : ℕ) :
    intBitEncoding.size (Int.negSucc value) =
      (Computability.encodeNat value).length + 1 :=
  rfl

end SymPlGH
