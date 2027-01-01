module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedCenterGrowth
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedEntryGrowth
public import SymPlGH.Bridge.Rational.RationalDyadicFloorBitSize

/-!
# Bit size of one guarded ellipsoid step

The computed outer precision and real entry bounds control the
canonical rational words of every printed center and shape entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- The real `5^k` envelope contributes only linearly many bits. -/
theorem ellipsoid_guarded_magnitude_size_le
    (k : ℕ) :
    Nat.size (5 ^ (k + 1) + 2) ≤
      3 * (k + 2) := by
  have hfive : 5 ^ (k + 1) ≤ 8 ^ (k + 1) := by
    gcongr
    omega
  have hone : (1 : ℕ) ≤ 8 ^ k :=
    one_le_pow₀ (by omega)
  have htwo : 2 ≤ 8 ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  have hbound :
      5 ^ (k + 1) + 2 <
        8 ^ (k + 2) := by
    calc
      5 ^ (k + 1) + 2 ≤
          8 ^ (k + 1) +
            8 ^ (k + 1) :=
        Nat.add_le_add hfive htwo
      _ < 8 * 8 ^ (k + 1) := by
        have hpositive : 0 < 8 ^ (k + 1) := by
          positivity
        omega
      _ = 8 ^ (k + 2) := by
        rw [pow_succ]
        ring
  apply Nat.size_le.mpr
  convert hbound using 1
  simp only [show (8 : ℕ) = 2 ^ 3 by decide,
    ← pow_mul]

/-- A single explicit quadratic bound absorbs the entry-height term
and the physically printed precision list. -/
theorem ellipsoid_guarded_step_bit_budget_le_poly
    (n k : ℕ) :
    3 * (Nat.size (5 ^ (k + 1) + 2) +
      16 * (n + k + 1) ^ 2) + 3 ≤
        64 * (n + k + 2) ^ 2 := by
  have hsize := ellipsoid_guarded_magnitude_size_le k
  have hbase :
      (n + k + 1) ^ 2 ≤
        (n + k + 2) ^ 2 := by
    gcongr
    omega
  have hwidth :
      n + k + 2 ≤ (n + k + 2) ^ 2 := by
    nlinarith [mul_nonneg
      (Nat.zero_le (n + k + 1))
      (Nat.zero_le (n + k + 1))]
  omega

/-- A guarded step prints every center coordinate with bit length
polynomial in the dimension and completed-cut count, provided its
input center and shape satisfy the fold's `5^k` bounds. -/
theorem rationalEllipsoidGuardedStepProgram_center_bitSize_le
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤
        (5 : ℝ) ^ completed.length)
    (hcenter : ∀ index : Fin n,
      |(center index : ℝ)| ≤
        (5 : ℝ) ^ completed.length)
    (index : Fin n) :
    ratBitEncoding.size
        (rationalEllipsoidGuardedStepProgram.run
          ((List.ofFn center,
              List.ofFn fun row : Fin n =>
                List.ofFn (shape row)),
            (List.ofFn normal, completed))).1[index.val]! ≤
      3 * (Nat.size
          (5 ^ (completed.length + 1) + 2) +
        16 * (n + completed.length + 1) ^ 2) + 3 := by
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ i : Fin n, normal i * image i
  let inner :=
    rationalSqrtContainmentPrecisionProgram.run quadratic
  let outer :=
    rationalEllipsoidDeterminantPrecisionProgram.run
      (List.ofFn center, completed)
  let raw : ℚ :=
    center index -
      rationalDyadicSqrtReciprocalProgram.run
        (quadratic, inner) /
          (n + 1 : ℚ) * image index
  let printed : ℚ :=
    (rationalEllipsoidGuardedStepProgram.run
      ((List.ofFn center,
          List.ofFn fun row : Fin n =>
            List.ofFn (shape row)),
        (List.ofFn normal, completed))).1[index.val]!
  have hprint :
      printed =
        rationalDyadicFloorProgram.run
          (raw, outer) := by
    dsimp [printed, raw, outer,
      inner, quadratic, image]
    rw [rationalEllipsoidGuardedStepProgram_run,
      rationalQuadraticFormProgram_finite,
      rationalEllipsoidCentralStepProgram_finite]
    simp
  have hbound :=
    rationalEllipsoidGuardedStepProgram_center_entry_abs_le
      center shape normal completed
      hshape hnormal
      ((5 : ℝ) ^ completed.length)
      (one_le_pow₀ (by norm_num))
      hentry index
  change
    |(printed : ℝ)| ≤
      |(center index : ℝ)| +
        2 * (5 : ℝ) ^ completed.length + 1 at hbound
  have hscale :
      (1 : ℝ) ≤ 5 ^ completed.length :=
    one_le_pow₀ (by norm_num)
  have hreal :
      |(printed : ℝ)| ≤
        (5 : ℝ) ^ (completed.length + 1) := by
    rw [pow_succ]
    nlinarith [hcenter index]
  have houtput :
      |printed| ≤
        (5 ^ (completed.length + 1) : ℕ) := by
    exact_mod_cast hreal
  have hbits :=
    rationalDyadicFloorProgram_bitSize_le_of_output_abs
      raw outer
      (5 ^ (completed.length + 1))
      (hprint ▸ houtput)
  have hlength :
      outer.length =
        16 * (n + completed.length + 1) ^ 2 := by
    dsimp [outer]
    rw [rationalEllipsoidDeterminantPrecisionProgram_run,
      List.length_replicate, List.length_ofFn]
  change ratBitEncoding.size printed ≤ _
  rw [hprint]
  simpa only [hlength] using hbits

/-- The same costed step prints every shape entry with the same
polynomial bit-length bound. -/
theorem rationalEllipsoidGuardedStepProgram_shape_bitSize_le
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤
        (5 : ℝ) ^ completed.length)
    (row column : Fin n) :
    ratBitEncoding.size
        ((rationalEllipsoidGuardedStepProgram.run
          ((List.ofFn center,
              List.ofFn fun i : Fin n =>
                List.ofFn (shape i)),
            (List.ofFn normal, completed))).2[row.val]!)[column.val]! ≤
      3 * (Nat.size
          (5 ^ (completed.length + 1) + 2) +
        16 * (n + completed.length + 1) ^ 2) + 3 := by
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ i : Fin n, normal i * image i
  let inner :=
    rationalSqrtContainmentPrecisionProgram.run quadratic
  let outer :=
    rationalEllipsoidDeterminantPrecisionProgram.run
      (List.ofFn center, completed)
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  let raw : ℚ :=
    factor *
      (shape row column -
        2 / ((dimension + 1) * quadratic) *
          image row * image column)
  let printed : ℚ :=
    ((rationalEllipsoidGuardedStepProgram.run
      ((List.ofFn center,
          List.ofFn fun i : Fin n =>
            List.ofFn (shape i)),
        (List.ofFn normal, completed))).2[row.val]!)[column.val]!
  have hprint :
      printed =
        rationalDyadicFloorProgram.run
          (raw, outer) := by
    dsimp [printed, raw, outer,
      inner, quadratic, image,
      dimension, factor]
    rw [rationalEllipsoidGuardedStepProgram_run,
      rationalQuadraticFormProgram_finite,
      rationalEllipsoidCentralStepProgram_finite]
    simp
  have hbound :=
    rationalEllipsoidGuardedStepProgram_shape_entry_abs_le_five
      center shape normal completed
      hn hshape hnormal
      ((5 : ℝ) ^ completed.length)
      (one_le_pow₀ (by norm_num))
      hentry row column
  have hreal :
      |(printed : ℝ)| ≤
        (5 : ℝ) ^ (completed.length + 1) := by
    simpa only [printed, pow_succ,
      mul_comm] using hbound
  have houtput :
      |printed| ≤
        (5 ^ (completed.length + 1) : ℕ) := by
    exact_mod_cast hreal
  have hbits :=
    rationalDyadicFloorProgram_bitSize_le_of_output_abs
      raw outer
      (5 ^ (completed.length + 1))
      (hprint ▸ houtput)
  have hlength :
      outer.length =
        16 * (n + completed.length + 1) ^ 2 := by
    dsimp [outer]
    rw [rationalEllipsoidDeterminantPrecisionProgram_run,
      List.length_replicate, List.length_ofFn]
  change ratBitEncoding.size printed ≤ _
  rw [hprint]
  simpa only [hlength] using hbits

/-- Every scalar in the physical guarded output has the same
quadratic bit-size budget. -/
theorem rationalEllipsoidGuardedStepProgram_entries_bitSize_le_poly
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤
        (5 : ℝ) ^ completed.length)
    (hcenter : ∀ index : Fin n,
      |(center index : ℝ)| ≤
        (5 : ℝ) ^ completed.length) :
    (∀ index : Fin n,
      ratBitEncoding.size
          (rationalEllipsoidGuardedStepProgram.run
            ((List.ofFn center,
                List.ofFn fun row : Fin n =>
                  List.ofFn (shape row)),
              (List.ofFn normal,
                completed))).1[index.val]! ≤
        64 * (n + completed.length + 2) ^ 2) ∧
    (∀ row column : Fin n,
      ratBitEncoding.size
          ((rationalEllipsoidGuardedStepProgram.run
            ((List.ofFn center,
                List.ofFn fun i : Fin n =>
                  List.ofFn (shape i)),
              (List.ofFn normal,
                completed))).2[row.val]!)[column.val]! ≤
        64 * (n + completed.length + 2) ^ 2) := by
  constructor
  · intro index
    exact
      (rationalEllipsoidGuardedStepProgram_center_bitSize_le
        center shape normal completed
        hshape hnormal hentry hcenter index).trans
      (ellipsoid_guarded_step_bit_budget_le_poly
        n completed.length)
  · intro row column
    exact
      (rationalEllipsoidGuardedStepProgram_shape_bitSize_le
        center shape normal completed
        hn hshape hnormal hentry row column).trans
      (ellipsoid_guarded_step_bit_budget_le_poly
        n completed.length)

end SymPlGH.Bridge
