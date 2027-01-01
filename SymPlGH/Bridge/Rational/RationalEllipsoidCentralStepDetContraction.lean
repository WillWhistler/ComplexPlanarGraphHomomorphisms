module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepDeterminant
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepDetError

/-!
# Rounded central-cut determinant contraction

The exact central-cut shape contracts by at least `1/(4n)` in
determinant. A determinant rounding error of at most half that gap
retains a `1/(8n)` contraction for the physically printed shape.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- A source-paid grid that meets the stated determinant error budget
retains a quantitative contraction of the physical rounded shape. -/
theorem rationalEllipsoidCentralStepProgram_shape_det_contracts
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (rawBound : ℝ)
    (hrawBound : 0 ≤ rawBound)
    (hraw :
      let image := shape.mulVec normal
      let quadratic : ℚ :=
        ∑ index : Fin n,
          normal index * image index
      let dimension : ℚ := n
      let factor : ℚ :=
        (2 * dimension ^ 2 + 3) /
          (2 * dimension ^ 2)
      ∀ row column : Fin n,
        |((factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column) : ℚ) : ℝ)| ≤
          rawBound)
    (hbudget :
      let delta : ℝ :=
        1 / (2 : ℝ) ^ roundPrecision.length
      (n.factorial : ℝ) * n * delta *
          (1 + rawBound + delta) ^ n ≤
        (1 / (8 * (n : ℝ))) *
          Matrix.det
            (fun row column : Fin n =>
              (shape row column : ℝ))) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        (((rationalEllipsoidCentralStepProgram.run
          ((List.ofFn center,
              List.ofFn fun i : Fin n =>
                List.ofFn (shape i)),
            (List.ofFn normal,
              (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ)
    printed.det ≤
      (1 - 1 / (8 * (n : ℝ))) *
        Matrix.det
          (fun row column : Fin n =>
            (shape row column : ℝ)) := by
  dsimp only at hraw hbudget ⊢
  let A : Matrix (Fin n) (Fin n) ℝ :=
    fun row column => (shape row column : ℝ)
  let c : Fin n → ℝ :=
    fun index => (normal index : ℝ)
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ index : Fin n,
      normal index * image index
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  let raw : Matrix (Fin n) (Fin n) ℝ :=
    fun row column =>
      ((factor *
        (shape row column -
          2 / ((dimension + 1) * quadratic) *
            image row * image column) : ℚ) : ℝ)
  let printed : Matrix (Fin n) (Fin n) ℝ :=
    fun row column =>
      (((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ)
  let delta : ℝ :=
    1 / (2 : ℝ) ^ roundPrecision.length
  have herror :=
    rationalEllipsoidCentralStepProgram_shape_det_error
      center shape normal sqrtPrecision roundPrecision
      rawBound hrawBound hraw
  change
    |raw.det - printed.det| ≤
      (n.factorial : ℝ) * n * delta *
        (1 + rawBound + delta) ^ n at herror
  change
    (n.factorial : ℝ) * n * delta *
        (1 + rawBound + delta) ^ n ≤
      (1 / (8 * (n : ℝ))) * A.det at hbudget
  have hq : c ⬝ᵥ (A *ᵥ c) ≠ 0 := by
    have hnonzero :=
      rationalColumn_real_ne_zero normal hnormal
    have hpos := hshape.dotProduct_mulVec_pos hnonzero
    change 0 < c ⬝ᵥ (A *ᵥ c) at hpos
    exact ne_of_gt hpos
  have hrawEq :=
    rationalEllipsoidCentralStep_raw_eq_rankOne
      shape normal
  change raw =
    matrixRankOneShape A c
      (2 / ((n : ℝ) + 1))
      ((2 * (n : ℝ) ^ 2 + 3) /
        (2 * (n : ℝ) ^ 2)) at hrawEq
  have hrawDet :
      raw.det =
        ((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) ^ n *
          A.det *
            (1 - 2 / ((n : ℝ) + 1)) := by
    rw [hrawEq]
    exact matrixRankOneShape_det A c
      (2 / ((n : ℝ) + 1))
      ((2 * (n : ℝ) ^ 2 + 3) /
        (2 * (n : ℝ) ^ 2)) hq
  have hdetPos : 0 < A.det := hshape.det_pos
  have hfactor :=
    matrix_central_cut_det_factor_le_gap hn
  have hrawGap :
      raw.det ≤
        (1 - 1 / (4 * (n : ℝ))) * A.det := by
    rw [hrawDet]
    nlinarith [mul_le_mul_of_nonneg_right hfactor
      (le_of_lt hdetPos)]
  have hprintedLe :
      printed.det ≤ raw.det +
        (n.factorial : ℝ) * n * delta *
          (1 + rawBound + delta) ^ n := by
    rw [abs_sub_comm] at herror
    have hleft := le_abs_self
      (printed.det - raw.det)
    linarith
  change
    printed.det ≤
      (1 - 1 / (8 * (n : ℝ))) * A.det
  have hnPos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le
      (by decide : 0 < 2) hn)
  have hnNe : (n : ℝ) ≠ 0 := ne_of_gt hnPos
  have hhalf :
      1 / (4 * (n : ℝ)) =
        2 * (1 / (8 * (n : ℝ))) := by
    field_simp
    ring
  rw [hhalf] at hrawGap
  nlinarith [hprintedLe, hrawGap, hbudget]

end SymPlGH.Bridge
