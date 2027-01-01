module

public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows
public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
public import SymPlGH.Encoding.List
public import Mathlib.Algebra.BigOperators.Fin

/-!
# One integer matrix behind a finite rational augmented system

The product of all canonical entry denominators is positive and
clears every entry. Its binary length is bounded by the sum of the
original entry lengths. This is the initial integer matrix used for
minor bounds in rational Gaussian elimination.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH

private theorem listPayloadSum_le_encodedSize
    {α : Type*} (encoding : BitEncoding α)
    (values : List α) :
    (values.map encoding.size).sum ≤
      (listBitEncoding encoding).size values := by
  induction values with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount]
  | cons value rest ih =>
      simp only [List.map_cons, List.sum_cons,
        listBitEncoding_size, listEncodingTokenCount] at *
      omega

/-- The total bit size of the entries is bounded by the encoding size. -/
theorem rationalAugmented_entryBits_le_encoding
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (∑ entry : Fin m × Fin (n + 1),
      ratBitEncoding.size
        (rationalAugmentedMatrix A b entry.1 entry.2)) ≤
      (listBitEncoding
        (listBitEncoding ratBitEncoding)).size
          (List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) := by
  let rows :=
    List.ofFn fun row : Fin m =>
      List.ofFn (rationalAugmentedMatrix A b row)
  have hinner :
      ∀ row ∈ rows,
        (row.map ratBitEncoding.size).sum ≤
          (listBitEncoding ratBitEncoding).size row := by
    intro row _
    exact listPayloadSum_le_encodedSize ratBitEncoding row
  have hsum := List.sum_le_sum hinner
  have houter :=
    listPayloadSum_le_encodedSize
      (listBitEncoding ratBitEncoding) rows
  rw [Fintype.sum_prod_type]
  calc
    (∑ row : Fin m, ∑ column : Fin (n + 1),
      ratBitEncoding.size
        (rationalAugmentedMatrix A b row column)) =
        (rows.map fun row =>
          (row.map ratBitEncoding.size).sum).sum := by
          simp only [rows, List.map_ofFn, List.sum_ofFn,
            Function.comp_def]
    _ ≤ (rows.map
        (listBitEncoding ratBitEncoding).size).sum :=
      hsum
    _ ≤ (listBitEncoding
        (listBitEncoding ratBitEncoding)).size rows :=
      houter

/-- The product of the denominators of all entries of the augmented matrix. -/
noncomputable def rationalAugmentedGlobalDenominator
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℕ :=
  ∏ entry : Fin m × Fin (n + 1),
    (rationalAugmentedMatrix A b entry.1 entry.2).den

/-- The global denominator of a rational augmented system is positive. -/
theorem rationalAugmentedGlobalDenominator_pos
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    0 < rationalAugmentedGlobalDenominator A b := by
  classical
  unfold rationalAugmentedGlobalDenominator
  exact Finset.prod_pos fun entry _ =>
    (rationalAugmentedMatrix A b entry.1 entry.2).den_pos

/-- Every entry denominator divides the global denominator. -/
theorem rationalAugmentedGlobalDenominator_dvd
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m) (column : Fin (n + 1)) :
    (rationalAugmentedMatrix A b row column).den ∣
      rationalAugmentedGlobalDenominator A b := by
  classical
  unfold rationalAugmentedGlobalDenominator
  exact Finset.dvd_prod_of_mem
    (fun entry : Fin m × Fin (n + 1) =>
      (rationalAugmentedMatrix A b entry.1 entry.2).den)
    (Finset.mem_univ (row, column))

/-- The global denominator has size at most the total entry size. -/
theorem rationalAugmentedGlobalDenominator_bitSize_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    natBitEncoding.size (rationalAugmentedGlobalDenominator A b) ≤
      1 + ∑ entry : Fin m × Fin (n + 1),
        ratBitEncoding.size
          (rationalAugmentedMatrix A b entry.1 entry.2) := by
  classical
  have hproduct :=
    natBitEncoding_size_finset_prod_le
      (Finset.univ : Finset (Fin m × Fin (n + 1)))
      (fun entry =>
        (rationalAugmentedMatrix A b entry.1 entry.2).den)
  have hentry :
      (∑ entry : Fin m × Fin (n + 1),
        natBitEncoding.size
          (rationalAugmentedMatrix A b entry.1 entry.2).den) ≤
        ∑ entry : Fin m × Fin (n + 1),
          ratBitEncoding.size
            (rationalAugmentedMatrix A b entry.1 entry.2) := by
    apply Finset.sum_le_sum
    intro entry _
    rw [ratBitEncoding_size]
    omega
  unfold rationalAugmentedGlobalDenominator
  exact hproduct.trans (Nat.add_le_add_left hentry 1)

/-- The bit size of the global denominator is bounded by the encoding size. -/
theorem rationalAugmentedGlobalDenominator_bitSize_le_encoding
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    natBitEncoding.size
        (rationalAugmentedGlobalDenominator A b) ≤
      1 +
        (listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) := by
  have hD := rationalAugmentedGlobalDenominator_bitSize_le A b
  have hsource := rationalAugmented_entryBits_le_encoding A b
  omega

/-- Integer entry of the globally cleared augmented matrix. -/
noncomputable def rationalAugmentedClearedEntry
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m) (column : Fin (n + 1)) : ℤ :=
  rationalClearedCoefficient
    (rationalAugmentedGlobalDenominator A b)
    (rationalAugmentedMatrix A b row column)

/-- The cleared entry is the entry times the global denominator. -/
theorem rationalAugmentedClearedEntry_cast
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m) (column : Fin (n + 1)) :
    (rationalAugmentedClearedEntry A b row column : ℚ) =
      (rationalAugmentedGlobalDenominator A b : ℚ) *
        rationalAugmentedMatrix A b row column := by
  exact rationalClearedCoefficient_cast
    (rationalAugmentedGlobalDenominator A b)
    (rationalAugmentedMatrix A b row column)
    (rationalAugmentedGlobalDenominator_dvd A b row column)

/-- The cleared entries have size bounded by the encoding size. -/
theorem rationalAugmentedClearedEntry_bitSize_le_encoding
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m) (column : Fin (n + 1)) :
    intBitEncoding.size
      (rationalAugmentedClearedEntry A b row column) ≤
      2 +
        (listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun r : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b r)) +
        ratBitEncoding.size
          (rationalAugmentedMatrix A b row column) := by
  have hD :=
    rationalAugmentedGlobalDenominator_bitSize_le_encoding
      A b
  have hentry := rationalClearedCoefficient_bitSize_le_input
    (rationalAugmentedGlobalDenominator A b)
    (rationalAugmentedMatrix A b row column)
  unfold rationalAugmentedClearedEntry
  omega

/-- The bit size of a cleared entry is bounded by the source size. -/
theorem rationalAugmentedClearedEntry_bitSize_le_source
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m) (column : Fin (n + 1)) :
    intBitEncoding.size
      (rationalAugmentedClearedEntry A b row column) ≤
      2 + 2 *
        (listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun r : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b r)) := by
  let rowValues :=
    List.ofFn (rationalAugmentedMatrix A b row)
  let rows :=
    List.ofFn fun r : Fin m =>
      List.ofFn (rationalAugmentedMatrix A b r)
  have hcellMem :
      rationalAugmentedMatrix A b row column ∈ rowValues :=
    List.mem_ofFn.mpr ⟨column, rfl⟩
  have hrowMem : rowValues ∈ rows :=
    List.mem_ofFn.mpr ⟨row, rfl⟩
  have hcell :
      ratBitEncoding.size
          (rationalAugmentedMatrix A b row column) ≤
        (listBitEncoding
          (listBitEncoding ratBitEncoding)).size rows :=
    (elementSize_le_listBitEncodingSize
      ratBitEncoding hcellMem).trans
        (elementSize_le_listBitEncodingSize
          (listBitEncoding ratBitEncoding) hrowMem)
  have hcleared :=
    rationalAugmentedClearedEntry_bitSize_le_encoding
      A b row column
  change intBitEncoding.size
      (rationalAugmentedClearedEntry A b row column) ≤
        2 + (listBitEncoding
          (listBitEncoding ratBitEncoding)).size rows +
          ratBitEncoding.size
            (rationalAugmentedMatrix A b row column) at hcleared
  change intBitEncoding.size
    (rationalAugmentedClearedEntry A b row column) ≤
      2 + 2 * (listBitEncoding
        (listBitEncoding ratBitEncoding)).size rows
  omega

end SymPlGH.Core
