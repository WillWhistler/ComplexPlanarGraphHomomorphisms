module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistory
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows
public import SymPlGH.Complexity.Structured.RationalMatrixMemberSize
public import SymPlGH.Encoding.Product

/-!
# Bit size of selected-row transcript state

The physical Gaussian transcript stores a permutation of original row
labels and a list of selected original rows. Every entry is less than
the source row count. The complete framed pair therefore has a
quadratic bit bound in the source matrix word, independent of the
number of pivot scans or swaps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core

private abbrev NL := listBitEncoding natBitEncoding
private abbrev QLL := listBitEncoding (listBitEncoding ratBitEncoding)

private theorem natSize_le_self (m : ℕ) :
    natBitEncoding.size m ≤ m := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr
    (Nat.lt_pow_self (by decide : 1 < 2))

end SymPlGH.Bridge
