module

public import SymPlGH.Core.Rational.RationalNormalizedPhaseIFin
public import SymPlGH.Core.Rational.RationalNormalizedWholeWitness
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Core.Rational.RationalFinsetSumBitBound
public import SymPlGH.Complexity.Structured.RationalDivisionSize

/-!
# Source size of the normalized phase-I system

The canonical unit-augmented input word pays for every original row,
column and rational coefficient. These facts are the input side of
the polynomial phase-I source-word bound.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- Complete normalized source size, including the explicit unit row
and right-hand side. -/
def rationalNormalizedUnitSourceBits
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℕ :=
  (listBitEncoding
    (listBitEncoding ratBitEncoding)).size
      (List.ofFn fun row : Fin (m + 1) =>
        List.ofFn (rationalAugmentedMatrix
          (rationalWithUnitRow A)
          (rationalWithUnitRHS b) row))

/-- The complete normalized word pays for each base column. -/
theorem rationalNormalizedUnitSourceBits_columns_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    n ≤ rationalNormalizedUnitSourceBits A b :=
  rationalNormalizedUnitSource_columnCount_le A b

/-- The complete normalized word pays for each original row. -/
theorem rationalNormalizedUnitSourceBits_rows_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    m + 1 ≤ rationalNormalizedUnitSourceBits A b := by
  let rows :=
    List.ofFn fun row : Fin (m + 1) =>
      List.ofFn (rationalAugmentedMatrix
        (rationalWithUnitRow A)
        (rationalWithUnitRHS b) row)
  have h :=
    length_le_listBitEncodingSize
      (listBitEncoding ratBitEncoding) rows
  simpa only [rows, List.length_ofFn,
    rationalNormalizedUnitSourceBits] using h

/-- Every original coefficient is paid for by the complete
unit-augmented input word. -/
theorem rationalNormalizedUnitSourceBits_coefficient_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m) (column : Fin n) :
    ratBitEncoding.size (A row column) ≤
      rationalNormalizedUnitSourceBits A b := by
  let U := rationalWithUnitRow A
  let c := rationalWithUnitRHS b
  have hsum := rationalAugmented_entryBits_le_encoding U c
  have hsingle :
      ratBitEncoding.size
        (rationalAugmentedMatrix U c
          (Fin.castSucc row) column.castSucc) ≤
        ∑ entry : Fin (m + 1) × Fin (n + 1),
          ratBitEncoding.size
            (rationalAugmentedMatrix U c entry.1 entry.2) := by
    apply Finset.single_le_sum
      (s := (Finset.univ :
        Finset (Fin (m + 1) × Fin (n + 1))))
      (f := fun entry =>
        ratBitEncoding.size
          (rationalAugmentedMatrix U c entry.1 entry.2))
      (a := (Fin.castSucc row, column.castSucc))
    · intro entry _
      exact Nat.zero_le _
    · exact Finset.mem_univ _
  simpa only [U, c, rationalAugmentedMatrix_castSucc,
    rationalWithUnitRow_old,
    rationalNormalizedUnitSourceBits] using
      hsingle.trans hsum

/-- Every original right-hand-side entry is paid for by the complete
unit-augmented input word. -/
theorem rationalNormalizedUnitSourceBits_rhs_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    ratBitEncoding.size (b row) ≤
      rationalNormalizedUnitSourceBits A b := by
  let U := rationalWithUnitRow A
  let c := rationalWithUnitRHS b
  have hsum := rationalAugmented_entryBits_le_encoding U c
  have hsingle :
      ratBitEncoding.size
        (rationalAugmentedMatrix U c
          (Fin.castSucc row) (Fin.last n)) ≤
        ∑ entry : Fin (m + 1) × Fin (n + 1),
          ratBitEncoding.size
            (rationalAugmentedMatrix U c entry.1 entry.2) := by
    apply Finset.single_le_sum
      (s := (Finset.univ :
        Finset (Fin (m + 1) × Fin (n + 1))))
      (f := fun entry =>
        ratBitEncoding.size
          (rationalAugmentedMatrix U c entry.1 entry.2))
      (a := (Fin.castSucc row, Fin.last n))
    · intro entry _
      exact Nat.zero_le _
    · exact Finset.mem_univ _
  simpa only [U, c, rationalAugmentedMatrix_last,
    rationalWithUnitRHS_old,
    rationalNormalizedUnitSourceBits] using
      hsingle.trans hsum

private theorem natCast_ratBits_le_source
    (n S : ℕ) (hn : n ≤ S) :
    ratBitEncoding.size (n : ℚ) ≤ 2 * S + 4 := by
  have hsize : Nat.size n ≤ n :=
    Nat.size_le.mpr n.lt_two_pow_self
  rw [ratBitEncoding_size_natCast,
    natBitEncoding_size_eq_natSize]
  omega

/-- Each row's absolute-coefficient sum has quadratic source-bit
size. -/
theorem rationalPhaseIRowAbs_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    ratBitEncoding.size
      (∑ j : Fin n, |A row j|) ≤
        32 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hn : n ≤ S :=
    rationalNormalizedUnitSourceBits_columns_le A b
  have hentry (j : Fin n) :
      ratBitEncoding.size |A row j| ≤
        3 * S + 3 := by
    have hsource :=
      rationalNormalizedUnitSourceBits_coefficient_le
        A b row j
    exact (ratBitEncoding_size_abs_le (A row j)).trans
      (by omega)
  have hsum :
      (∑ j : Fin n, ratBitEncoding.size |A row j|) ≤
        n * (3 * S + 3) := by
    calc
      _ ≤ ∑ _j : Fin n, (3 * S + 3) := by
        apply Finset.sum_le_sum
        intro j _
        exact hentry j
      _ = n * (3 * S + 3) := by simp
  have hbits :=
    ratBitEncoding_size_finset_sum_le
      (Finset.univ : Finset (Fin n))
      (fun j => |A row j|)
  simp only [Finset.card_univ, Fintype.card_fin] at hbits
  have hmul := Nat.mul_le_mul_right (3 * S + 3) hn
  nlinarith

/-- The product of the variable count and one absolute RHS entry
also has quadratic source-bit size. -/
theorem rationalPhaseIRowRHS_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    ratBitEncoding.size ((n : ℚ) * |b row|) ≤
      32 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hn : n ≤ S :=
    rationalNormalizedUnitSourceBits_columns_le A b
  have hcast := natCast_ratBits_le_source n S hn
  have hb := rationalNormalizedUnitSourceBits_rhs_le A b row
  have habs := ratBitEncoding_size_abs_le (b row)
  have hmul := ratBitEncoding_size_mul_le (n : ℚ) |b row|
  nlinarith

/-- The individual summand in the phase-I row budget has quadratic
source-bit size. -/
theorem rationalPhaseIRowBudgetTerm_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    ratBitEncoding.size
      ((∑ j : Fin n, |A row j|) + (n : ℚ) * |b row|) ≤
        256 * (rationalNormalizedUnitSourceBits A b + 1) ^ 2 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hleft := rationalPhaseIRowAbs_bitSize_le A b row
  have hright := rationalPhaseIRowRHS_bitSize_le A b row
  change ratBitEncoding.size (∑ j : Fin n, |A row j|) ≤
    32 * (S + 1) ^ 2 at hleft
  change ratBitEncoding.size ((n : ℚ) * |b row|) ≤
    32 * (S + 1) ^ 2 at hright
  have hadd := ratBitEncoding_size_add_le
    (∑ j : Fin n, |A row j|)
    ((n : ℚ) * |b row|)
  have hsq : 1 ≤ (S + 1) ^ 2 :=
    Nat.one_le_pow 2 (S + 1) (by omega)
  change ratBitEncoding.size
    ((∑ j : Fin n, |A row j|) + (n : ℚ) * |b row|) ≤
      256 * (S + 1) ^ 2
  omega

/-- The phase-I row budget has cubic source-bit size. -/
theorem rationalPhaseIRowBudget_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ratBitEncoding.size (rationalPhaseIRowBudget A b) ≤
      1024 * (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hm : m ≤ S := by
    have h := rationalNormalizedUnitSourceBits_rows_le A b
    omega
  have hterm (row : Fin m) :
      ratBitEncoding.size
        ((∑ j : Fin n, |A row j|) +
          (n : ℚ) * |b row|) ≤
        256 * (S + 1) ^ 2 :=
    rationalPhaseIRowBudgetTerm_bitSize_le A b row
  have hsum :
      (∑ row : Fin m,
        ratBitEncoding.size
          ((∑ j : Fin n, |A row j|) +
            (n : ℚ) * |b row|)) ≤
          m * (256 * (S + 1) ^ 2) := by
    calc
      _ ≤ ∑ _row : Fin m, (256 * (S + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro row _
        exact hterm row
      _ = m * (256 * (S + 1) ^ 2) := by simp
  have hbits :=
    ratBitEncoding_size_finset_sum_le
      (Finset.univ : Finset (Fin m))
      (fun row =>
        (∑ j : Fin n, |A row j|) +
          (n : ℚ) * |b row|)
  simp only [Finset.card_univ, Fintype.card_fin] at hbits
  have hmul := Nat.mul_le_mul_right
    (256 * (S + 1) ^ 2) hm
  change ratBitEncoding.size
    (rationalPhaseIRowBudget A b) ≤
      1024 * (S + 1) ^ 3
  unfold rationalPhaseIRowBudget
  nlinarith

/-- The magnifier used by the phase-I rows has cubic source-bit
size. -/
theorem rationalPhaseIMagnifier_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ratBitEncoding.size (rationalPhaseIMagnifier A b) ≤
      16384 * (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hbudget := rationalPhaseIRowBudget_bitSize_le A b
  change ratBitEncoding.size
    (rationalPhaseIRowBudget A b) ≤
      1024 * (S + 1) ^ 3 at hbudget
  have hOne : ratBitEncoding.size (1 : ℚ) ≤ 8 := by decide
  have hFour : ratBitEncoding.size (4 : ℚ) ≤ 16 := by decide
  have hadd := ratBitEncoding_size_add_le
    (rationalPhaseIRowBudget A b) 1
  have hmul := ratBitEncoding_size_mul_le
    (4 : ℚ) (rationalPhaseIRowBudget A b + 1)
  have hcube : 1 ≤ (S + 1) ^ 3 :=
    Nat.one_le_pow 3 (S + 1) (by omega)
  change ratBitEncoding.size
    (4 * (rationalPhaseIRowBudget A b + 1)) ≤
      16384 * (S + 1) ^ 3
  omega

/-- The finite row family contains the original rows and two mass
rows. -/
theorem rationalPhaseIRow_card (m : ℕ) :
    Fintype.card (RationalPhaseIRow m) = m + 2 := by
  simp [RationalPhaseIRow]

/-- The finite column family contains base, two residual and spare
blocks. -/
theorem rationalPhaseIColumn_card (m n : ℕ) :
    Fintype.card (RationalPhaseIColumn m n) =
      n + 2 * m + 1 := by
  simp [RationalPhaseIColumn]
  omega

/-- Every entry of the structured phase-I coefficient matrix has
cubic source-bit size. -/
theorem rationalPhaseIMatrix_entryBits_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : RationalPhaseIRow m)
    (column : RationalPhaseIColumn m n) :
    ratBitEncoding.size
      (rationalPhaseIMatrix A
        (rationalPhaseIMagnifier A b) row column) ≤
      65536 * (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
  let S := rationalNormalizedUnitSourceBits A b
  let M := rationalPhaseIMagnifier A b
  have hM : ratBitEncoding.size M ≤
      16384 * (S + 1) ^ 3 :=
    rationalPhaseIMagnifier_bitSize_le A b
  have hcube : 1 ≤ (S + 1) ^ 3 :=
    Nat.one_le_pow 3 (S + 1) (by omega)
  have hS : S ≤ (S + 1) ^ 3 := by
    nlinarith [Nat.one_le_pow 2 (S + 1) (by omega)]
  have h2A (r : Fin m) (j : Fin n) :
      ratBitEncoding.size (2 * A r j) ≤
        65536 * (S + 1) ^ 3 := by
    have htwo : ratBitEncoding.size (2 : ℚ) ≤ 16 := by decide
    have hA := rationalNormalizedUnitSourceBits_coefficient_le
      A b r j
    have hmul := ratBitEncoding_size_mul_le
      (2 : ℚ) (A r j)
    nlinarith
  have hnegM :
      ratBitEncoding.size (-M) ≤
        65536 * (S + 1) ^ 3 := by
    have hneg := ratBitEncoding_size_neg_le M
    omega
  have hzero :
      ratBitEncoding.size (0 : ℚ) ≤
        65536 * (S + 1) ^ 3 := by
    have hconst : ratBitEncoding.size (0 : ℚ) ≤ 16 := by decide
    omega
  have hone :
      ratBitEncoding.size (1 : ℚ) ≤
        65536 * (S + 1) ^ 3 := by
    have hconst : ratBitEncoding.size (1 : ℚ) ≤ 16 := by decide
    omega
  cases row with
  | inl r =>
      cases column with
      | inl j =>
          simpa only [rationalPhaseIMatrix] using h2A r j
      | inr rest =>
          cases rest with
          | inl r' =>
              by_cases h : r' = r
              · have hM' : ratBitEncoding.size M ≤
                    65536 * (S + 1) ^ 3 := by omega
                simpa [rationalPhaseIMatrix, h] using hM'
              · simpa [rationalPhaseIMatrix, h] using hzero
          | inr rest =>
              cases rest with
              | inl r' =>
                  by_cases h : r' = r
                  · simpa [rationalPhaseIMatrix, h] using hnegM
                  · simpa [rationalPhaseIMatrix, h] using hzero
              | inr u =>
                  simpa only [rationalPhaseIMatrix] using hzero
  | inr rest =>
      cases rest with
      | inl u =>
          cases column with
          | inl j =>
              simpa only [rationalPhaseIMatrix] using hone
          | inr rest =>
              simpa only [rationalPhaseIMatrix] using hzero
      | inr u =>
          cases column <;>
            simpa only [rationalPhaseIMatrix] using hone

/-- Every phase-I right-hand-side entry has cubic source-bit size. -/
theorem rationalPhaseIRHS_entryBits_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : RationalPhaseIRow m) :
    ratBitEncoding.size (rationalPhaseIRHS b row) ≤
      65536 * (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
  let S := rationalNormalizedUnitSourceBits A b
  have hcube : 1 ≤ (S + 1) ^ 3 :=
    Nat.one_le_pow 3 (S + 1) (by omega)
  have hS : S ≤ (S + 1) ^ 3 := by
    nlinarith [Nat.one_le_pow 2 (S + 1) (by omega)]
  cases row with
  | inl r =>
      have h := rationalNormalizedUnitSourceBits_rhs_le
        A b r
      simpa only [rationalPhaseIRHS] using
        h.trans (by omega : S ≤ 65536 * (S + 1) ^ 3)
  | inr rest =>
      cases rest with
      | inl u =>
          have h : ratBitEncoding.size (1 / 2 : ℚ) ≤
              16 := by
            norm_num [ratBitEncoding_size]
            decide
          simpa only [rationalPhaseIRHS] using
            h.trans (by omega : 16 ≤ 65536 * (S + 1) ^ 3)
      | inr u =>
          have h : ratBitEncoding.size (1 : ℚ) ≤
              16 := by decide
          simpa only [rationalPhaseIRHS] using
            h.trans (by omega : 16 ≤ 65536 * (S + 1) ^ 3)

/-- Every augmented entry of the reindexed phase-I matrix has the
same cubic source-bit bound. -/
theorem rationalPhaseIFinAugmented_entryBits_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin (Fintype.card (RationalPhaseIRow m)))
    (column : Fin
      (Fintype.card (RationalPhaseIColumn m n) + 1)) :
    ratBitEncoding.size
      (rationalAugmentedMatrix
        (rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b))
        (rationalPhaseIFinRHS b) row column) ≤
      65536 * (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
  let eR := rationalPhaseIRowEquivFin m
  let eC := rationalPhaseIColumnEquivFin m n
  by_cases hcol :
      column.val <
        Fintype.card (RationalPhaseIColumn m n)
  · let j : Fin (Fintype.card
        (RationalPhaseIColumn m n)) :=
      ⟨column.val, hcol⟩
    have hentry :=
      rationalPhaseIMatrix_entryBits_le A b
        (eR.symm row) (eC.symm j)
    have hfin :
        ratBitEncoding.size
          (rationalPhaseIFinMatrix A
            (rationalPhaseIMagnifier A b) row j) ≤
          65536 *
            (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
      change ratBitEncoding.size
        (rationalPhaseIMatrix A
          (rationalPhaseIMagnifier A b)
          (eR.symm row) (eC.symm j)) ≤
          65536 *
            (rationalNormalizedUnitSourceBits A b + 1) ^ 3
      exact hentry
    simpa only [rationalAugmentedMatrix, hcol,
      dite_true] using hfin
  · have hentry :=
      rationalPhaseIRHS_entryBits_le A b (eR.symm row)
    have hfin :
        ratBitEncoding.size
          (rationalPhaseIFinRHS b row) ≤
          65536 *
            (rationalNormalizedUnitSourceBits A b + 1) ^ 3 := by
      simpa only [rationalPhaseIFinRHS, eR,
        Function.comp_apply] using hentry
    simpa only [rationalAugmentedMatrix, hcol,
      dite_false] using hfin

/-- Complete framed word size of the reindexed phase-I augmented
matrix. -/
noncomputable def rationalPhaseISourceBits
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℕ :=
  (listBitEncoding
    (listBitEncoding ratBitEncoding)).size
      (List.ofFn fun row :
        Fin (Fintype.card (RationalPhaseIRow m)) =>
        List.ofFn (rationalAugmentedMatrix
          (rationalPhaseIFinMatrix A
            (rationalPhaseIMagnifier A b))
          (rationalPhaseIFinRHS b) row))

/-- The phase-I augmented matrix word has polynomial size in the
complete unit-augmented original word. -/
theorem rationalPhaseISourceBits_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalPhaseISourceBits A b ≤
      16777216 *
        (rationalNormalizedUnitSourceBits A b + 1) ^ 5 := by
  let S := rationalNormalizedUnitSourceBits A b
  let t := S + 1
  let rows := Fintype.card (RationalPhaseIRow m)
  let cols := Fintype.card (RationalPhaseIColumn m n) + 1
  let B := 65536 * t ^ 3
  have hm : m + 1 ≤ S :=
    rationalNormalizedUnitSourceBits_rows_le A b
  have hn : n ≤ S :=
    rationalNormalizedUnitSourceBits_columns_le A b
  have hrows : rows ≤ 2 * t := by
    change Fintype.card (RationalPhaseIRow m) ≤ 2 * t
    rw [rationalPhaseIRow_card]
    omega
  have hcols : cols ≤ 4 * t := by
    change Fintype.card (RationalPhaseIColumn m n) + 1 ≤
      4 * t
    rw [rationalPhaseIColumn_card]
    omega
  have ht3 : 1 ≤ t ^ 3 :=
    Nat.one_le_pow 3 t (by omega)
  have ht4 : 1 ≤ t ^ 4 :=
    Nat.one_le_pow 4 t (by omega)
  have ht5 : 1 ≤ t ^ 5 :=
    Nat.one_le_pow 5 t (by omega)
  have hB : B + 1 ≤ 65537 * t ^ 3 := by
    dsimp [B]
    omega
  have hproduct :
      cols * (B + 1) ≤ 4 * 65537 * t ^ 4 := by
    calc
      _ ≤ (4 * t) * (B + 1) :=
        Nat.mul_le_mul_right _ hcols
      _ ≤ (4 * t) * (65537 * t ^ 3) :=
        Nat.mul_le_mul_left _ hB
      _ = 4 * 65537 * t ^ 4 := by ring
  have hinner (row : Fin rows) :
      (listBitEncoding ratBitEncoding).size
        (List.ofFn
          (rationalAugmentedMatrix
            (rationalPhaseIFinMatrix A
              (rationalPhaseIMagnifier A b))
            (rationalPhaseIFinRHS b) row)) ≤
        1048576 * t ^ 4 := by
    have hbound :=
      listBitEncoding_size_le
        ratBitEncoding
        (List.ofFn
          (rationalAugmentedMatrix
            (rationalPhaseIFinMatrix A
              (rationalPhaseIMagnifier A b))
            (rationalPhaseIFinRHS b) row))
        B (by
          intro value hvalue
          obtain ⟨column, rfl⟩ := List.mem_ofFn.mp hvalue
          exact rationalPhaseIFinAugmented_entryBits_le
            A b row column)
    simp only [List.length_ofFn] at hbound
    have hmajor :
        2 * (cols * (B + 1) + 1) ≤
          1048576 * t ^ 4 := by omega
    exact hbound.trans hmajor
  have hrowProduct :
      rows * (1048576 * t ^ 4 + 1) ≤
        2 * 1048577 * t ^ 5 := by
    have hplus :
        1048576 * t ^ 4 + 1 ≤
          1048577 * t ^ 4 := by omega
    calc
      _ ≤ (2 * t) * (1048576 * t ^ 4 + 1) :=
        Nat.mul_le_mul_right _ hrows
      _ ≤ (2 * t) * (1048577 * t ^ 4) :=
        Nat.mul_le_mul_left _ hplus
      _ = 2 * 1048577 * t ^ 5 := by ring
  let source :=
    List.ofFn fun row : Fin rows =>
      List.ofFn (rationalAugmentedMatrix
        (rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b))
        (rationalPhaseIFinRHS b) row)
  have houter :=
    listBitEncoding_size_le
      (listBitEncoding ratBitEncoding)
      source (1048576 * t ^ 4) (by
        intro row hrow
        obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrow
        exact hinner index)
  simp only [source, List.length_ofFn] at houter
  change rationalPhaseISourceBits A b ≤
    16777216 * t ^ 5
  have hmajor :
      2 * (rows * (1048576 * t ^ 4 + 1) + 1) ≤
        16777216 * t ^ 5 := by omega
  exact houter.trans hmajor

/-- A threshold whose binary exponent is a fixed polynomial in the
complete unit-augmented input word. -/
def rationalNormalizedInputGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℚ :=
  (1 : ℚ) /
    (2 ^ (8 *
      (16777216 *
        (rationalNormalizedUnitSourceBits A b + 1) ^ 5 + 1) ^ 2) : ℕ)

/-- The input gap of a normalized rational system is positive. -/
theorem rationalNormalizedInputGap_pos
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    0 < rationalNormalizedInputGap A b := by
  unfold rationalNormalizedInputGap
  positivity

/-- The input-relative threshold is no larger than the threshold
computed from the complete phase-I word. -/
theorem rationalNormalizedInputGap_le_phaseGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedInputGap A b ≤
      rationalNormalizedPhaseSourceGap A b := by
  let S := rationalNormalizedUnitSourceBits A b
  let P := 16777216 * (S + 1) ^ 5
  let eP := 8 * (P + 1) ^ 2
  have hdenP : (0 : ℚ) < (2 ^ eP : ℕ) := by positivity
  by_cases hn : n = 0
  · simp only [rationalNormalizedPhaseSourceGap,
      hn, ite_true]
    change (1 : ℚ) / (2 ^ eP : ℕ) ≤ 1
    have hpow : (1 : ℚ) ≤ (2 ^ eP : ℕ) := by
      exact_mod_cast Nat.one_le_pow eP 2 (by omega)
    exact (div_le_iff₀ hdenP).mpr (by simpa only [one_mul] using hpow)
  · let Q := rationalPhaseISourceBits A b
    simp only [rationalNormalizedPhaseSourceGap, hn, ite_false]
    have hsource : Q ≤ P :=
      rationalPhaseISourceBits_le A b
    have hexp : 8 * (Q + 1) ^ 2 ≤ eP := by
      have hsq :=
        Nat.pow_le_pow_left
          (Nat.add_le_add_right hsource 1) 2
      exact Nat.mul_le_mul_left 8 hsq
    have hpow : 2 ^ (8 * (Q + 1) ^ 2) ≤
        2 ^ eP :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hexp
    have hdenQ : (0 : ℚ) <
        (2 ^ (8 * (Q + 1) ^ 2) : ℕ) := by positivity
    have hpowQ :
        ((2 ^ (8 * (Q + 1) ^ 2) : ℕ) : ℚ) ≤
          ((2 ^ eP : ℕ) : ℚ) := by
      exact_mod_cast hpow
    change (1 : ℚ) / (2 ^ eP : ℕ) ≤
      rationalNormalizedSourceGap
        (rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b))
        (rationalPhaseIFinRHS b)
    unfold rationalNormalizedSourceGap
    change (1 : ℚ) / (2 ^ eP : ℕ) ≤
      (1 : ℚ) / (2 ^ (8 * (Q + 1) ^ 2) : ℕ)
    apply (div_le_div_iff₀ hdenP hdenQ).mpr
    simpa only [one_mul] using hpowQ

/-- An infeasible normalized rational system has no point in the
relaxation at the explicit polynomial-input threshold. -/
theorem rationalNormalized_noRelaxationAtInputGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hinfeasible : ¬ ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1)
    (y : Fin n → ℚ) :
    ¬ normalizedEqualityRelaxed A b
      (rationalNormalizedInputGap A b) y := by
  intro hy
  exact rationalNormalized_noRelaxationAtSourceGap
    A b hinfeasible y
      (normalizedEqualityRelaxed_mono A b
        (rationalNormalizedInputGap A b)
        (rationalNormalizedPhaseSourceGap A b)
        y (rationalNormalizedInputGap_le_phaseGap A b) hy)

end SymPlGH.Core
