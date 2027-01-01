module

public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Encoding.Basic

/-!
# Primitive encoding-size comparisons

The statement uses Mathlib's binary natural-number code, mapped into its
six-symbol alphabet. Mapping symbols does not change length, so its primitive
bit sizes agree exactly with the integrated Boolean-string model.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The statement's binary code of a natural number has the length of its bit encoding. -/
theorem encodeNat_length_eq_natBitEncoding_size (n : ℕ) :
    (encodeNat n).length = natBitEncoding.size n := by
  simp [encodeNat_length]

end SymPlGH.Bridge
