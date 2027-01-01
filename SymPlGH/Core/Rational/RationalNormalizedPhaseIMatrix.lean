module

public import SymPlGH.Core.Rational.RationalNormalizedRelaxedSimplex

/-!
# Finite matrix presentation of phase-I feasibility

The four phase-I variable blocks and three row blocks are represented
by finite sum types. Their matrix has an explicit unit row, allowing
the basic-point and determinant theorems to be applied after finite
reindexing.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- Base, positive residual, negative residual, and spare variable
indices. -/
abbrev RationalPhaseIColumn (m n : ℕ) :=
  Sum (Fin n) (Sum (Fin m) (Sum (Fin m) Unit))

/-- Original row, half-mass row, and unit row indices. -/
abbrev RationalPhaseIRow (m : ℕ) :=
  Sum (Fin m) (Sum Unit Unit)

/-- Flatten a phase-I point into finite matrix coordinates. -/
def rationalPhaseICoordinates
    {m n : ℕ} (p : RationalPhaseIPoint m n) :
    RationalPhaseIColumn m n → ℚ
  | .inl j => p.base j
  | .inr (.inl row) => p.positive row
  | .inr (.inr (.inl row)) => p.negative row
  | .inr (.inr (.inr _)) => p.spare

/-- The rational equality matrix of phase I. -/
def rationalPhaseIMatrix
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ) :
    Matrix (RationalPhaseIRow m) (RationalPhaseIColumn m n) ℚ
  | .inl row, .inl j => 2 * A row j
  | .inl row, .inr (.inl r) => if r = row then M else 0
  | .inl row, .inr (.inr (.inl r)) =>
      if r = row then -M else 0
  | .inl _, .inr (.inr (.inr _)) => 0
  | .inr (.inl _), .inl _ => 1
  | .inr (.inl _), .inr _ => 0
  | .inr (.inr _), _ => 1

/-- The phase-I RHS, including half mass and unit mass. -/
def rationalPhaseIRHS
    {m : ℕ} (b : Fin m → ℚ) :
    RationalPhaseIRow m → ℚ
  | .inl row => b row
  | .inr (.inl _) => 1 / 2
  | .inr (.inr _) => 1

/-- The unit row is literally one on every phase-I coordinate. -/
theorem rationalPhaseIMatrix_unitRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ) (col : RationalPhaseIColumn m n) :
    rationalPhaseIMatrix A M (.inr (.inr ())) col = 1 := by
  cases col <;> rfl

/-- The right-hand side of the unit row is one. -/
theorem rationalPhaseIRHS_unitRow
    {m : ℕ} (b : Fin m → ℚ) :
    rationalPhaseIRHS b (.inr (.inr ())) = 1 := rfl

/-- The phase-I linear cost as a coefficient vector on the matrix
columns. -/
def rationalPhaseICostCoefficients
    {m n : ℕ} : RationalPhaseIColumn m n → ℚ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

/-- The phase one cost is the sum over columns of the cost coefficient times the coordinate of the
    point. -/
theorem rationalPhaseICost_as_sum
    {m n : ℕ} (p : RationalPhaseIPoint m n) :
    (∑ col : RationalPhaseIColumn m n,
      rationalPhaseICostCoefficients col *
        rationalPhaseICoordinates p col) =
      rationalPhaseICost p := by
  simp [RationalPhaseIColumn, Fintype.sum_sum_type,
    rationalPhaseICostCoefficients,
    rationalPhaseICoordinates, rationalPhaseICost,
    Finset.sum_add_distrib]

/-- At an original row, the phase I matrix applied to the coordinates of `p` gives twice that row
    of `A` applied to the base of `p`, plus `M` times the positive minus the negative coordinate. -/
theorem rationalPhaseIMatrix_originalRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ) (p : RationalPhaseIPoint m n)
    (row : Fin m) :
    (rationalPhaseIMatrix A M *ᵥ
      rationalPhaseICoordinates p) (.inl row) =
      2 * (∑ j : Fin n, A row j * p.base j) +
        M * (p.positive row - p.negative row) := by
  simp [Matrix.mulVec, dotProduct,
    RationalPhaseIColumn, Fintype.sum_sum_type,
    rationalPhaseIMatrix, rationalPhaseICoordinates,
    Finset.sum_ite_eq', Finset.mul_sum]
  ring_nf

/-- At the half row, the phase I matrix applied to the coordinates of `p` gives the sum of the base
    coordinates of `p`. -/
theorem rationalPhaseIMatrix_halfRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ) (p : RationalPhaseIPoint m n) :
    (rationalPhaseIMatrix A M *ᵥ
      rationalPhaseICoordinates p) (.inr (.inl ())) =
        ∑ j : Fin n, p.base j := by
  simp [Matrix.mulVec, dotProduct,
    RationalPhaseIColumn, Fintype.sum_sum_type,
    rationalPhaseIMatrix, rationalPhaseICoordinates]

/-- At the total row, the phase I matrix applied to the coordinates of `p` gives the sum of the
    base coordinates plus the cost of `p` plus its spare coordinate. -/
theorem rationalPhaseIMatrix_totalRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ) (p : RationalPhaseIPoint m n) :
    (rationalPhaseIMatrix A M *ᵥ
      rationalPhaseICoordinates p) (.inr (.inr ())) =
        (∑ j : Fin n, p.base j) +
          rationalPhaseICost p + p.spare := by
  simp [Matrix.mulVec, dotProduct,
    RationalPhaseIColumn, Fintype.sum_sum_type,
    rationalPhaseIMatrix, rationalPhaseICoordinates,
    rationalPhaseICost, Finset.sum_add_distrib]
  abel

/-- Matrix feasibility is exactly the structured phase-I predicate. -/
theorem rationalPhaseIMatrix_feasible_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ)
    (p : RationalPhaseIPoint m n) :
    rationalPhaseIFeasible A b M p ↔
      (∀ col : RationalPhaseIColumn m n,
        0 ≤ rationalPhaseICoordinates p col) ∧
      rationalPhaseIMatrix A M *ᵥ
        rationalPhaseICoordinates p = rationalPhaseIRHS b := by
  constructor
  · rintro ⟨hbase, hpos, hneg, hspare, hhalf,
      hrows, htotal⟩
    refine ⟨?_, ?_⟩
    · intro col
      cases col with
      | inl j => exact hbase j
      | inr rest =>
        cases rest with
        | inl row => exact hpos row
        | inr rest =>
          cases rest with
          | inl row => exact hneg row
          | inr u => exact hspare
    · funext row
      cases row with
      | inl r =>
          exact (rationalPhaseIMatrix_originalRow A M p r).trans
            (hrows r)
      | inr rest =>
          cases rest with
          | inl u =>
              exact (rationalPhaseIMatrix_halfRow A M p).trans
                hhalf
          | inr u =>
              exact (rationalPhaseIMatrix_totalRow A M p).trans
                htotal
  · rintro ⟨hnonneg, hrows⟩
    refine ⟨fun j => hnonneg (.inl j),
      fun row => hnonneg (.inr (.inl row)),
      fun row => hnonneg (.inr (.inr (.inl row))),
      hnonneg (.inr (.inr (.inr ()))), ?_, ?_, ?_⟩
    · have h := congrFun hrows (.inr (.inl ()))
      simpa only [rationalPhaseIMatrix_halfRow,
        rationalPhaseIRHS] using h
    · intro row
      have h := congrFun hrows (.inl row)
      simpa only [rationalPhaseIMatrix_originalRow,
        rationalPhaseIRHS] using h
    · have h := congrFun hrows (.inr (.inr ()))
      simpa only [rationalPhaseIMatrix_totalRow,
        rationalPhaseIRHS] using h

end SymPlGH.Core
