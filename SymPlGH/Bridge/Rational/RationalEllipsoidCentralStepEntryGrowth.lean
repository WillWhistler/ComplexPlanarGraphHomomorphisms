module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepRawEntryBound
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepMatrixError

/-!
# Entry growth of a printed central cut

The exact shape has entries bounded by four times the input bound.
Dyadic floor rounding adds at most one, so an input bound at least
one grows by at most a factor of five in one physical cut.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- A printed central-cut shape has entry bound `5M` whenever its
positive-definite input has entry bound `M ≥ 1`. -/
theorem rationalEllipsoidCentralStepProgram_shape_entry_abs_le_five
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
    (M : ℝ) (hM : 1 ≤ M)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤ M)
    (row column : Fin n) :
    let printed : ℝ :=
      (((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ)
    |printed| ≤ 5 * M := by
  dsimp only
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ index : Fin n,
      normal index * image index
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  let raw : ℝ :=
    ((factor *
      (shape row column -
        2 / ((dimension + 1) * quadratic) *
          image row * image column) : ℚ) : ℝ)
  let printed : ℝ :=
    (((rationalEllipsoidCentralStepProgram.run
      ((List.ofFn center,
          List.ofFn fun i : Fin n =>
            List.ofFn (shape i)),
        (List.ofFn normal,
          (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ)
  let delta : ℝ :=
    1 / (2 : ℝ) ^ roundPrecision.length
  have hraw :=
    rationalEllipsoidCentralStep_raw_entry_abs_le_four
      shape normal hn hshape hnormal
      M (by linarith) hentry row column
  change |raw| ≤ 4 * M at hraw
  have hround :=
    rationalEllipsoidCentralStepProgram_shape_error_real
      center shape normal sqrtPrecision
      roundPrecision row column
  change
    0 ≤ raw - printed ∧ raw - printed < delta at hround
  have hdelta : delta ≤ 1 := by
    dsimp [delta]
    apply (div_le_iff₀ (by positivity :
      0 < (2 : ℝ) ^ roundPrecision.length)).2
    have hpow :
        (1 : ℝ) ≤ 2 ^ roundPrecision.length :=
      one_le_pow₀ (by norm_num)
    nlinarith
  have hprinted : |printed| ≤ |raw| + |raw - printed| := by
    calc
      |printed| = |raw - (raw - printed)| := by
        congr 1
        ring
      _ ≤ |raw| + |raw - printed| :=
        abs_sub _ _
  have herr : |raw - printed| ≤ 1 := by
    rw [abs_of_nonneg hround.1]
    exact hround.2.le.trans hdelta
  change |printed| ≤ 5 * M
  linarith

end SymPlGH.Bridge
