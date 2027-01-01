module

public import SymPlGH.Core.EllipsoidDeterminantPrecisionSchedule
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepInputBoundDetContraction
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram

/-!
# Determinant precision from fold-size invariants

The explicit outer precision budget turns the guarded fold's entry
and determinant bounds into the numerical premise of the physical
central-cut contraction theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- At an outer precision whose length is the explicit determinant
budget, a physical cut contracts the rounded determinant whenever
the input has the fold's entry and determinant bounds. -/
theorem rationalEllipsoidCentralStepProgram_shape_det_contracts_at_budget
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (k : ℕ) (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤
        (5 : ℝ) ^ k)
    (hdet :
      (1 / (6 : ℝ) ^ k) ^ n ≤
        Matrix.det
          (fun row column : Fin n =>
            (shape row column : ℝ)))
    (hprecision :
      ellipsoidDeterminantPrecision n k ≤
        roundPrecision.length) :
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
  have hcore :=
    ellipsoid_determinant_grid_budget_of_le
      n k roundPrecision.length hn hprecision
  dsimp only at hcore
  have hbudget :
      let delta : ℝ :=
        1 / (2 : ℝ) ^ roundPrecision.length
      (n.factorial : ℝ) * n * delta *
          (1 + 4 * (5 : ℝ) ^ k + delta) ^ n ≤
        (1 / (8 * (n : ℝ))) *
          Matrix.det
            (fun row column : Fin n =>
              (shape row column : ℝ)) := by
    dsimp only
    exact hcore.trans
      (mul_le_mul_of_nonneg_left hdet
        (by positivity))
  exact
    rationalEllipsoidCentralStepProgram_shape_det_contracts_of_input_bound
      center shape normal sqrtPrecision
      roundPrecision hn hshape hnormal
      ((5 : ℝ) ^ k)
      (by positivity) hentry hbudget

/-- The costed guarded cut chooses enough outer bits to retain the
rounded determinant contraction, using the fold's entry and
determinant bounds at the completed-cut count. -/
theorem rationalEllipsoidGuardedStepProgram_shape_det_contracts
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
    (hdet :
      (1 / (6 : ℝ) ^ completed.length) ^ n ≤
        Matrix.det
          (fun row column : Fin n =>
            (shape row column : ℝ))) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        (((rationalEllipsoidGuardedStepProgram.run
          ((List.ofFn center,
              List.ofFn fun i : Fin n =>
                List.ofFn (shape i)),
            (List.ofFn normal, completed))).2[row.val]!)[column.val]! : ℚ)
    printed.det ≤
      (1 - 1 / (8 * (n : ℝ))) *
        Matrix.det
          (fun row column : Fin n =>
            (shape row column : ℝ)) := by
  dsimp only
  rw [rationalEllipsoidGuardedStepProgram_run]
  have hprecision :
      ellipsoidDeterminantPrecision n completed.length ≤
        (rationalEllipsoidDeterminantPrecisionProgram.run
          (List.ofFn center, completed)).length := by
    rw [rationalEllipsoidDeterminantPrecisionProgram_run,
      List.length_replicate, List.length_ofFn]
    exact ellipsoidDeterminantPrecision_le_poly
      n completed.length
  exact
    rationalEllipsoidCentralStepProgram_shape_det_contracts_at_budget
      center shape normal
      (rationalSqrtContainmentPrecisionProgram.run
        (rationalQuadraticFormProgram.run
          (List.ofFn fun row : Fin n =>
            List.ofFn (shape row),
            List.ofFn normal)))
      (rationalEllipsoidDeterminantPrecisionProgram.run
        (List.ofFn center, completed))
      completed.length hn hshape hnormal hentry hdet hprecision

end SymPlGH.Bridge
