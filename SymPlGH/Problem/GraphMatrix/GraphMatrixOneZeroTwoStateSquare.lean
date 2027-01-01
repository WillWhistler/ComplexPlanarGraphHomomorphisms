module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareSemantics
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRectangularRankMinor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Positive matrix square of a two-state interaction with one zero diagonal

For a fixed symmetric natural matrix `[[a,b],[b,c]]`, one private
degree-two vertex per source edge produces its ordinary matrix square.
When `b>0` and exactly one diagonal cell is zero, all cells of the
square are positive and its determinant is `b^4`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Every entry of the series matrix is the corresponding entry of
the displayed symmetric square table. -/
theorem seriesSquareMatrix_positiveTwoState
    (a b c : ℕ) (first second : Fin 2) :
    seriesSquareMatrix (positiveTwoStateMatrix a b c) first second =
      positiveTwoStateMatrix
        (a * a + b * b) (b * (a + c)) (b * b + c * c)
          first second := by
  fin_cases first <;> fin_cases second <;>
    simp [seriesSquareMatrix, positiveTwoStateMatrix,
      Fin.sum_univ_two] <;> ring

/-- The one-zero-diagonal hypothesis gives all three positive entries
and a nonzero rank-two minor for the squared table. -/
theorem oneZeroTwoStateSquare_rankData
    (a b c : ℕ) (hb : 0 < b)
    (hzero : (a = 0 ∧ 0 < c) ∨ (c = 0 ∧ 0 < a)) :
    0 < a * a + b * b ∧
      0 < b * (a + c) ∧
      0 < b * b + c * c ∧
      (a * a + b * b) * (b * b + c * c) ≠
        (b * (a + c)) * (b * (a + c)) := by
  have hb2 : 0 < b * b := Nat.mul_pos hb hb
  rcases hzero with ⟨rfl, hc⟩ | ⟨rfl, ha⟩
  · have hbc : 0 < b * c := Nat.mul_pos hb hc
    have hdet :
        (b * c) * (b * c) + (b * b) * (b * b) =
          (b * b) * (b * b + c * c) := by ring
    have hb4 : 0 < (b * b) * (b * b) :=
      Nat.mul_pos hb2 hb2
    constructor
    · simpa using hb2
    constructor
    · simpa using hbc
    constructor
    · omega
    · simp only [zero_mul, zero_add]
      omega
  · have hab : 0 < b * a := Nat.mul_pos hb ha
    have hdet :
        (b * a) * (b * a) + (b * b) * (b * b) =
          (a * a + b * b) * (b * b) := by ring
    have hb4 : 0 < (b * b) * (b * b) :=
      Nat.mul_pos hb2 hb2
    constructor
    · omega
    constructor
    · simpa [add_comm] using hab
    constructor
    · simpa using hb2
    · simp only [mul_zero, add_zero]
      omega

/-- The public one-center-per-edge query evaluates the squared
positive table on the original checked source. -/
theorem seriesSquareCode_value_positiveTwoState
    (a b c : ℕ) (source : Code) :
    value (positiveTwoStateMatrix a b c)
        (seriesSquareCode source) =
      value (positiveTwoStateMatrix
        (a * a + b * b) (b * (a + c)) (b * b + c * c))
          source := by
  rw [seriesSquareCode_value]
  congr 1
  funext first second
  exact seriesSquareMatrix_positiveTwoState a b c first second

end SymPlGH.Problem.GraphMatrix
