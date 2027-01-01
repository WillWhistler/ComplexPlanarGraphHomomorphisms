module

public import SymPlGH.Core.Matrix.MatrixRankOneEntryBound
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepRawMargin

/-!
# Entry bound for the rational central-cut shape

The exact rank-one correction of a positive-definite input matrix
inherits a coordinate bound from the input shape itself. No bound on
the cut normal or the quadratic denominator is needed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- The unrounded rational central-cut shape has real entries bounded
by four times any input entry bound. -/
theorem rationalEllipsoidCentralStep_raw_entry_abs_le_four
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤ M) :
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
    ∀ row column : Fin n,
      |raw row column| ≤ 4 * M := by
  dsimp only
  let A : Matrix (Fin n) (Fin n) ℝ :=
    fun row column => (shape row column : ℝ)
  let c : Fin n → ℝ :=
    fun index => (normal index : ℝ)
  have hraw :=
    rationalEllipsoidCentralStep_raw_eq_rankOne
      shape normal
  intro row column
  dsimp only at hraw
  have hrow := congrFun (congrFun hraw row) column
  rw [hrow]
  exact matrix_central_cut_shape_entry_abs_le_four
    hn A hshape c
    (rationalColumn_real_ne_zero normal hnormal)
    M hM (by simpa [A] using hentry)
    row column

end SymPlGH.Bridge
