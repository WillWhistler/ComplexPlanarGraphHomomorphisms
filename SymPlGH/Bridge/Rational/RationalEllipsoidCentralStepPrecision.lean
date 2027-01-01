module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepRawMargin
public import SymPlGH.Core.EllipsoidPrecisionSchedule
public import SymPlGH.Complexity.Structured.RationalEllipsoidOuterPrecisionProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidScheduledStepProgram

/-!
# Precision schedule for repeated rational central cuts

A shape with quadratic margin `6⁻ᵏ` can take one printed cut when
the outer precision has `Nat.size n + 3(k+1)` frames. The output
has margin `6⁻⁽ᵏ⁺¹⁾` and is positive definite.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- A source-sized outer precision preserves the explicit geometric
margin through one physical central-cut update. -/
theorem rationalEllipsoidCentralStepProgram_shape_next_margin
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (k : ℕ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ k) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector))
    (hprecision :
      Nat.size n + 3 * (k + 1) ≤
        roundPrecision.length)
    (vector : Fin n → ℝ) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        ((((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)
    (1 / (6 : ℝ) ^ (k + 1)) *
        (∑ index : Fin n,
          vector index ^ 2) ≤
      star vector ⬝ᵥ (printed *ᵥ vector) := by
  dsimp only
  let inputMargin : ℝ := 1 / (6 : ℝ) ^ k
  let grid : ℝ :=
    1 / (2 : ℝ) ^ roundPrecision.length
  let factor : ℝ :=
    ((2 * (n : ℝ) ^ 2 + 3) /
        (2 * (n : ℝ) ^ 2)) *
      (1 - 2 / ((n : ℝ) + 1))
  let nextMargin : ℝ := 1 / (6 : ℝ) ^ (k + 1)
  have hinputPositive : 0 < inputMargin := by
    dsimp [inputMargin]
    positivity
  have hgrid :
      (n : ℝ) * grid < nextMargin := by
    exact ellipsoid_dyadic_grid_lt_next_margin_of_le
      n k roundPrecision.length hprecision
  have hfactor : (1 / 3 : ℝ) ≤ factor := by
    exact matrix_central_cut_factor_ge_one_third n hn
  have hscaled :
      inputMargin / 3 ≤ factor * inputMargin := by
    calc
      inputMargin / 3 =
          (1 / 3 : ℝ) * inputMargin := by ring
      _ ≤ factor * inputMargin :=
        mul_le_mul_of_nonneg_right hfactor
          hinputPositive.le
  have hnext : nextMargin = inputMargin / 6 := by
    dsimp [nextMargin, inputMargin]
    rw [pow_succ]
    ring
  have hscalar :
      nextMargin ≤
        factor * inputMargin - (n : ℝ) * grid := by
    rw [hnext] at hgrid ⊢
    linarith
  have hsquares :
      0 ≤ ∑ index : Fin n,
        vector index ^ 2 :=
    Finset.sum_nonneg fun index _ =>
      sq_nonneg (vector index)
  have hprinted :=
    rationalEllipsoidCentralStepProgram_shape_printed_margin
      center shape normal sqrtPrecision roundPrecision
      hn hshape hnormal inputMargin
      (by simpa [inputMargin] using hmargin)
      vector
  change
    (factor * inputMargin - (n : ℝ) * grid) *
        (∑ index : Fin n,
          vector index ^ 2) ≤
      star vector ⬝ᵥ
        ((fun row column : Fin n =>
          ((((rationalEllipsoidCentralStepProgram.run
          ((List.ofFn center,
              List.ofFn fun i : Fin n =>
                List.ofFn (shape i)),
            (List.ofFn normal,
              (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)) *ᵥ
          vector) at hprinted
  exact le_trans
    (mul_le_mul_of_nonneg_right hscalar hsquares)
    hprinted

/-- The same precision schedule gives the two shape facts needed by
the next cut: positive definiteness and the next explicit margin. -/
theorem rationalEllipsoidCentralStepProgram_shape_step_invariant
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (k : ℕ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ k) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector))
    (hprecision :
      Nat.size n + 3 * (k + 1) ≤
        roundPrecision.length) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        ((((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)
    printed.PosDef ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ (k + 1)) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ (printed *ᵥ vector) := by
  dsimp only
  have hgrid :=
    ellipsoid_dyadic_grid_lt_next_margin_of_le
      n k roundPrecision.length hprecision
  have hnext :
      (1 : ℝ) / 6 ^ (k + 1) =
        (1 / (6 : ℝ) ^ k) / 6 := by
    rw [pow_succ]
    ring
  rw [hnext] at hgrid
  have hpositive :
      (0 : ℝ) < 1 / 6 ^ k := by
    positivity
  have hgridThird :
      (n : ℝ) *
          (1 / (2 : ℝ) ^ roundPrecision.length) <
        (1 / (6 : ℝ) ^ k) / 3 := by
    linarith
  constructor
  · exact
      rationalEllipsoidCentralStepProgram_shape_posDef_of_third_margin
        center shape normal sqrtPrecision roundPrecision
        hn hshape hnormal (1 / (6 : ℝ) ^ k)
        hpositive hmargin hgridThird
  · intro vector
    exact
      rationalEllipsoidCentralStepProgram_shape_next_margin
        center shape normal sqrtPrecision roundPrecision
        k hn hshape hnormal hmargin hprecision vector

/-- The physically printed outer precision list discharges the
precision premise from a center frame and cut-history markers. -/
theorem rationalEllipsoidCentralStepProgram_shape_source_precision_invariant
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision : List ℕ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ completed.length) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector)) :
    let roundPrecision :=
      rationalEllipsoidOuterPrecisionProgram.run
        (List.ofFn center, completed)
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        ((((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)
    printed.PosDef ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ (completed.length + 1)) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ (printed *ᵥ vector) := by
  dsimp only
  have hlength :
      (rationalEllipsoidOuterPrecisionProgram.run
        (List.ofFn center, completed)).length =
          n + 3 * (completed.length + 1) := by
    rw [rationalEllipsoidOuterPrecisionProgram_run,
      List.length_replicate, List.length_ofFn]
  have hsize : Nat.size n ≤ n :=
    Nat.size_le.mpr n.lt_two_pow_self
  have hprecision :
      Nat.size n + 3 * (completed.length + 1) ≤
        (rationalEllipsoidOuterPrecisionProgram.run
          (List.ofFn center, completed)).length := by
    rw [hlength]
    exact Nat.add_le_add_right hsize _
  exact rationalEllipsoidCentralStepProgram_shape_step_invariant
    center shape normal sqrtPrecision
    (rationalEllipsoidOuterPrecisionProgram.run
      (List.ofFn center, completed))
    completed.length hn hshape hnormal hmargin hprecision


/-- The composed physical central-step machine preserves positive
definiteness and advances the explicit margin recurrence. -/
theorem rationalEllipsoidScheduledStepProgram_shape_invariant
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (inner : List ℕ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ completed.length) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector)) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        ((((rationalEllipsoidScheduledStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (inner, completed)))).2[row.val]!)[column.val]! : ℚ) : ℝ)
    printed.PosDef ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ (completed.length + 1)) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ (printed *ᵥ vector) := by
  dsimp only
  rw [rationalEllipsoidScheduledStepProgram_run]
  exact
    rationalEllipsoidCentralStepProgram_shape_source_precision_invariant
      center shape normal inner completed
      hn hshape hnormal hmargin


end SymPlGH.Bridge
