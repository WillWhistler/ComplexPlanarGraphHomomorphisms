module

public import SymPlGH.Problem.PfaffianFieldFactorHeight
public import SymPlGH.Encoding.FinitePi

/-!
# Canonical input word for fixed-field Pfaffian matrices

The output-size theorem uses the largest matrix-entry word. A nested finite
table encoding contains each complete entry word and also pays for the
matrix dimension. These are the basic input-size comparisons needed by a
polynomial-time Pfaffian evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open scoped Classical

private theorem natSize_le_self_add_one (n : ℕ) :
    Nat.size n ≤ n + 1 := by
  have h := encodeNat_length_le_self_add_one n
  have hsize : (encodeNat n).length = Nat.size n := by
    simpa [encodeNat_length, natBitEncoding_size] using
      (natBitEncoding_size_eq_natSize n)
  rwa [hsize] at h

end SymPlGH.Problem
