module

public import SymPlGH.Complexity.Structured.RationalMatrixMemberSize
public import Mathlib.Tactic.Linarith

/-!
# Framed matrix size from source-sized entries

This encoding lemma is independent of Gaussian elimination. It
turns a bound on every physical entry, together with retained row
and column counts, into one bound on the complete matrix word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- If a rational matrix has at most `R` rows, each with at most `C` entries of encoded size at
    most `S`, its encoded size is at most `2 (R (2 (C (S + 1) + 1) + 1) + 1)`. -/
theorem rationalMatrixBitSize_le_of_entryBound
    (rows : List (List ℚ))
    (rowCountCap columnCountCap entryCap : ℕ)
    (hrows : rows.length ≤ rowCountCap)
    (hcolumns : ∀ row ∈ rows,
      row.length ≤ columnCountCap)
    (hentries : ∀ row ∈ rows,
      ∀ entry ∈ row,
        ratBitEncoding.size entry ≤ entryCap) :
    (listBitEncoding
      (listBitEncoding ratBitEncoding)).size rows ≤
      2 * (rowCountCap *
        (2 * (columnCountCap * (entryCap + 1) + 1) +
          1) + 1) := by
  let rowCap :=
    2 * (columnCountCap * (entryCap + 1) + 1)
  have hrowBound : ∀ row ∈ rows,
      (listBitEncoding ratBitEncoding).size row ≤
        rowCap := by
    intro row hmem
    have hinner := listBitEncoding_size_le
      ratBitEncoding row entryCap
        (hentries row hmem)
    have hmul := Nat.mul_le_mul_right
      (entryCap + 1) (hcolumns row hmem)
    dsimp [rowCap]
    omega
  have hmatrix := listBitEncoding_size_le
    (listBitEncoding ratBitEncoding) rows rowCap
      hrowBound
  have hmul := Nat.mul_le_mul_right
    (rowCap + 1) hrows
  dsimp [rowCap] at hmatrix hmul
  omega

/-- The inactive Gaussian envelope is at most `32768 (s + 1) ^ 4`. -/
theorem rationalGaussianInactiveEnvelope_quartic
    (sourceBits : ℕ) :
    2 * sourceBits + 1 +
        2 * (sourceBits *
          (2 * (sourceBits *
            (6 * (512 * (sourceBits + 1) ^ 2) +
              3 + 1) + 1) + 1) + 1) ≤
      32768 * (sourceBits + 1) ^ 4 := by
  nlinarith [Nat.zero_le (sourceBits ^ 2),
    Nat.zero_le (sourceBits ^ 3),
    Nat.zero_le (sourceBits ^ 4)]

/-- A fixed inactive-row envelope `6B+3`, with active source-minor
budget `B=512(S+1)^2`, yields a quartic complete Gaussian-state
word bound independent of the number of pivots. -/
theorem rationalGaussianStateBitSize_quartic_of_inactiveEnvelope
    (rank : ℕ) (rows : List (List ℚ))
    (sourceBits : ℕ)
    (hrank : rank ≤ sourceBits)
    (hrows : rows.length ≤ sourceBits)
    (hcolumns : ∀ row ∈ rows,
      row.length ≤ sourceBits)
    (hentries : ∀ row ∈ rows,
      ∀ entry ∈ row,
        ratBitEncoding.size entry ≤
          6 * (512 * (sourceBits + 1) ^ 2) + 3) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
          (rank, rows) ≤
      32768 * (sourceBits + 1) ^ 4 := by
  have hmatrix := rationalMatrixBitSize_le_of_entryBound
    rows sourceBits sourceBits
      (6 * (512 * (sourceBits + 1) ^ 2) + 3)
      hrows hcolumns hentries
  have hrankSize : natBitEncoding.size rank ≤
      sourceBits := by
    rw [natBitEncoding_size_eq_natSize]
    exact (SymPlGH.natSize_le_self rank).trans hrank
  have henvelope :=
    rationalGaussianInactiveEnvelope_quartic sourceBits
  simp only [prodBitEncoding_size]
  omega

end SymPlGH.Complexity.Structured
