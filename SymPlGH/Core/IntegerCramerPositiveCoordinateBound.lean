module

public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# A positive coordinate of a source-bounded integer square system

For an integer square system whose matrix fits the original input
word, Cramer's rule makes each coordinate an integer divided by a
nonzero integer determinant. The determinant bit bound gives
a uniform positive gap for every positive coordinate.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH
open Matrix
open SymPlGH.Complexity.Structured

/-- Cramer's rule for integer matrices. -/
theorem integerMatrix_cramer_coordinate
    {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)
    (c : Fin k → ℤ) (x : Fin k → ℚ)
    (hsolve : B.map (fun z : ℤ => (z : ℚ)) *ᵥ x =
      fun j => (c j : ℚ)) (i : Fin k) :
    ((B.updateCol i c).det : ℚ) =
      (B.det : ℚ) * x i := by
  let R := B.map (fun z : ℤ => (z : ℚ))
  let d : Fin k → ℚ := fun j => (c j : ℚ)
  change R *ᵥ x = d at hsolve
  have hcramer : R.cramer d = R.det • x := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hsolve]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun hcramer i
  have hmatrix : R.updateCol i d =
      (B.updateCol i c).map (fun z : ℤ => (z : ℚ)) := by
    ext j l
    simp [R, d, Matrix.updateCol_apply]
  simpa [Matrix.cramer_apply, hmatrix, ← Int.cast_det,
    R, Pi.smul_apply, smul_eq_mul] using hi

/-- Every coordinate of an invertible integer square system has
quadratic bit length in a common entry and dimension budget. -/
theorem integerMatrix_solution_coordinate_bitSize_le
    {k sourceBits : ℕ}
    (B : Matrix (Fin k) (Fin k) ℤ)
    (c : Fin k → ℤ) (x : Fin k → ℚ)
    (horder : k ≤ sourceBits)
    (hdet : B.det ≠ 0)
    (hentry : ∀ row column,
      intBitEncoding.size (B row column) ≤ 2 + 2 * sourceBits)
    (hrhs : ∀ row,
      intBitEncoding.size (c row) ≤ 2 + 2 * sourceBits)
    (hsolve : B.map (fun z : ℤ => (z : ℚ)) *ᵥ x =
      fun j => (c j : ℚ))
    (i : Fin k) :
    ratBitEncoding.size (x i) ≤
      128 * (sourceBits + 1) ^ 2 := by
  have hnumEntry : ∀ row column,
      intBitEncoding.size ((B.updateCol i c) row column) ≤
        2 + 2 * sourceBits := by
    intro row column
    by_cases hcolumn : column = i
    · simpa [Matrix.updateCol_apply, hcolumn] using hrhs row
    · simpa [Matrix.updateCol_apply, hcolumn] using
        hentry row column
  have hnum := integerMatrix_det_bitSize_le_square
    k sourceBits (B.updateCol i c) horder hnumEntry
  have hden := integerMatrix_det_bitSize_le_square
    k sourceBits B horder hentry
  have hnumInt :=
    intBitEncoding_size_le_natAbs_add_one
      (B.updateCol i c).det
  have hdenInt :=
    intBitEncoding_size_le_natAbs_add_one B.det
  have hdetQ : (B.det : ℚ) ≠ 0 := by
    exact_mod_cast hdet
  have hcoordinate :
      x i = ((B.updateCol i c).det : ℚ) / (B.det : ℚ) := by
    apply (eq_div_iff hdetQ).mpr
    simpa only [mul_comm] using
      (integerMatrix_cramer_coordinate B c x hsolve i).symm
  rw [hcoordinate]
  have hquot := ratBitEncoding_size_div_le
    ((B.updateCol i c).det : ℚ) (B.det : ℚ)
  rw [ratBitEncoding_size_intCast,
    ratBitEncoding_size_intCast] at hquot
  have hsq : 1 ≤ (sourceBits + 1) ^ 2 := by
    nlinarith
  omega

/-- A positive rational coordinate of a square integer system is at
least the reciprocal of the determinant budget supplied by its source
word. The right-hand side needs no size bound for this lower bound. -/
theorem integerMatrix_positive_solution_coordinate_lower_bound
    {k sourceBits : ℕ}
    (B : Matrix (Fin k) (Fin k) ℤ)
    (c : Fin k → ℤ) (x : Fin k → ℚ)
    (horder : k ≤ sourceBits)
    (hdet : B.det ≠ 0)
    (hentry : ∀ row column,
      intBitEncoding.size (B row column) ≤ 2 + 2 * sourceBits)
    (hsolve : B.map (fun z : ℤ => (z : ℚ)) *ᵥ x =
      fun j => (c j : ℚ))
    (i : Fin k) (hpositive : 0 < x i) :
    (1 : ℚ) / (2 ^ (8 * (sourceBits + 1) ^ 2) : ℕ) ≤ x i := by
  let budget := 8 * (sourceBits + 1) ^ 2
  have hdetSize := integerMatrix_det_bitSize_le_square
    k sourceBits B horder hentry
  have hdetBound : B.det.natAbs < 2 ^ budget := by
    rw [natBitEncoding_size_eq_natSize] at hdetSize
    exact (Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right (by omega) hdetSize)
  have hcramer := integerMatrix_cramer_coordinate B c x hsolve i
  have hnumNonzero : (B.updateCol i c).det ≠ 0 := by
    intro hz
    have hzero : (B.det : ℚ) * x i = 0 := by
      simpa [hz] using hcramer.symm
    have hDcast : (B.det : ℚ) = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpositive)
    exact hdet (by exact_mod_cast hDcast)
  have hnumOne : (1 : ℚ) ≤ |((B.updateCol i c).det : ℚ)| := by
    have hnat : 1 ≤ (B.updateCol i c).det.natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnumNonzero)
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_one] using
      (show (1 : ℚ) ≤
        ((B.updateCol i c).det.natAbs : ℚ) by exact_mod_cast hnat)
  have hdetLe : |(B.det : ℚ)| ≤ (2 ^ budget : ℚ) := by
    have hnat : B.det.natAbs ≤ 2 ^ budget := hdetBound.le
    simpa only [Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_pow, Nat.cast_ofNat] using
      (show (B.det.natAbs : ℚ) ≤
        ((2 ^ budget : ℕ) : ℚ) by exact_mod_cast hnat)
  have hnumEq : |((B.updateCol i c).det : ℚ)| =
      |(B.det : ℚ)| * x i := by
    rw [hcramer, abs_mul, abs_of_pos hpositive]
  have hsmall : (1 : ℚ) ≤ (2 ^ budget : ℚ) * x i := by
    calc
      1 ≤ |((B.updateCol i c).det : ℚ)| := hnumOne
      _ = |(B.det : ℚ)| * x i := hnumEq
      _ ≤ (2 ^ budget : ℚ) * x i :=
        mul_le_mul_of_nonneg_right hdetLe hpositive.le
  apply (div_le_iff₀ (by positivity : (0 : ℚ) <
    ((2 ^ budget : ℕ) : ℚ))).mpr
  simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hsmall

/-- A selected rational square subsystem has the same solutions after
the common denominator clears every cell of the augmented source
matrix. -/
theorem rationalAugmentedClearedSelected_mulVec
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (rows : Fin k → Fin m) (columns : Fin k → Fin n)
    (x : Fin k → ℚ)
    (hsolve : ∀ i : Fin k,
      ∑ j : Fin k, A (rows i) (columns j) * x j =
        b (rows i)) :
    Matrix.map (fun i j : Fin k => rationalAugmentedClearedEntry
        A b (rows i) (columns j).castSucc)
      (fun z : ℤ => (z : ℚ)) *ᵥ x =
      (fun i : Fin k =>
        (rationalAugmentedClearedEntry
          A b (rows i) (Fin.last n) : ℚ)) := by
  ext i
  change (∑ j : Fin k,
    (rationalAugmentedClearedEntry A b
      (rows i) (columns j).castSucc : ℚ) * x j) =
        (rationalAugmentedClearedEntry A b
          (rows i) (Fin.last n) : ℚ)
  simp_rw [rationalAugmentedClearedEntry_cast,
    rationalAugmentedMatrix_castSucc]
  rw [rationalAugmentedMatrix_last]
  calc
    ∑ j : Fin k,
        (rationalAugmentedGlobalDenominator A b : ℚ) *
          A (rows i) (columns j) * x j =
        (rationalAugmentedGlobalDenominator A b : ℚ) *
          ∑ j : Fin k, A (rows i) (columns j) * x j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = (rationalAugmentedGlobalDenominator A b : ℚ) *
        b (rows i) := by rw [hsolve i]

/-- On a selected invertible rational square subsystem, a positive
coordinate is separated from zero by a reciprocal power of two whose
exponent is quadratic in the entire canonical augmented source word. -/
theorem rationalAugmentedSelected_positive_coordinate_lower_bound
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (rows : Fin k → Fin m) (columns : Fin k → Fin n)
    (x : Fin k → ℚ)
    (horder : k ≤ m)
    (hdet : (Matrix.det (fun i j : Fin k =>
      rationalAugmentedClearedEntry A b
        (rows i) (columns j).castSucc)) ≠ 0)
    (hsolve : ∀ i : Fin k,
      ∑ j : Fin k, A (rows i) (columns j) * x j =
        b (rows i))
    (i : Fin k) (hpositive : 0 < x i) :
    (1 : ℚ) / (2 ^ (8 *
      ((listBitEncoding
        (listBitEncoding ratBitEncoding)).size
          (List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2) : ℕ) ≤
      x i := by
  let S := (listBitEncoding
    (listBitEncoding ratBitEncoding)).size
      (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row))
  let B : Matrix (Fin k) (Fin k) ℤ :=
    fun r s => rationalAugmentedClearedEntry A b
      (rows r) (columns s).castSucc
  let c : Fin k → ℤ := fun r =>
    rationalAugmentedClearedEntry A b (rows r) (Fin.last n)
  have hm : m ≤ S := by
    have h := length_le_listBitEncodingSize
      (listBitEncoding ratBitEncoding)
      (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row))
    simpa only [List.length_ofFn] using h
  have hentry : ∀ r s : Fin k,
      intBitEncoding.size (B r s) ≤ 2 + 2 * S := by
    intro r s
    exact rationalAugmentedClearedEntry_bitSize_le_source
      A b (rows r) (columns s).castSucc
  have hsystem : B.map (fun z : ℤ => (z : ℚ)) *ᵥ x =
      (fun r => (c r : ℚ)) :=
    rationalAugmentedClearedSelected_mulVec
      A b rows columns x hsolve
  exact integerMatrix_positive_solution_coordinate_lower_bound
    B c x (horder.trans hm) hdet hentry hsystem i hpositive

/-- Every coordinate of a selected invertible rational subsystem
has quadratic encoded size in the complete original augmented source
word, including coordinates that are zero. -/
theorem rationalAugmentedSelected_solution_coordinate_bitSize_le
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (rows : Fin k → Fin m) (columns : Fin k → Fin n)
    (x : Fin k → ℚ)
    (horder : k ≤ m)
    (hdet : (Matrix.det (fun i j : Fin k =>
      rationalAugmentedClearedEntry A b
        (rows i) (columns j).castSucc)) ≠ 0)
    (hsolve : ∀ i : Fin k,
      ∑ j : Fin k, A (rows i) (columns j) * x j =
        b (rows i))
    (i : Fin k) :
    ratBitEncoding.size (x i) ≤
      128 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2 := by
  let S := (listBitEncoding
    (listBitEncoding ratBitEncoding)).size
      (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row))
  let B : Matrix (Fin k) (Fin k) ℤ :=
    fun r s => rationalAugmentedClearedEntry A b
      (rows r) (columns s).castSucc
  let c : Fin k → ℤ := fun r =>
    rationalAugmentedClearedEntry A b (rows r) (Fin.last n)
  have hm : m ≤ S := by
    have h := length_le_listBitEncodingSize
      (listBitEncoding ratBitEncoding)
      (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row))
    simpa only [List.length_ofFn] using h
  have hentry : ∀ r s : Fin k,
      intBitEncoding.size (B r s) ≤ 2 + 2 * S := by
    intro r s
    exact rationalAugmentedClearedEntry_bitSize_le_source
      A b (rows r) (columns s).castSucc
  have hrhs : ∀ r : Fin k,
      intBitEncoding.size (c r) ≤ 2 + 2 * S := by
    intro r
    exact rationalAugmentedClearedEntry_bitSize_le_source
      A b (rows r) (Fin.last n)
  have hsystem : B.map (fun z : ℤ => (z : ℚ)) *ᵥ x =
      (fun r => (c r : ℚ)) :=
    rationalAugmentedClearedSelected_mulVec
      A b rows columns x hsolve
  exact integerMatrix_solution_coordinate_bitSize_le
    B c x (horder.trans hm) hdet hentry hrhs hsystem i

end SymPlGH.Core
