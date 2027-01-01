module

public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import SymPlGH.Complexity.Structured.RationalMatrixRankOneProgram

/-!
# Typed readout of source-paid rank-one rational matrix arithmetic
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- The physical quadratic-form printer agrees with `cᵀ A c` on a
finite, canonically ordered square matrix. -/
theorem rationalQuadraticFormProgram_finite
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (column : Fin n → ℚ) :
    rationalQuadraticFormProgram.run
        (List.ofFn fun row : Fin n => List.ofFn (A row),
          List.ofFn column) =
      ∑ index : Fin n,
        column index * (A.mulVec column) index := by
  rw [rationalQuadraticFormProgram_run,
    rationalMatrixVectorProgram_finite,
    rationalDotProductProgram_finite]

/-- The physical outer-product printer agrees with the finite rank-one
matrix `left · rightᵀ`. -/
theorem rationalOuterProductProgram_finite
    {m n : ℕ}
    (left : Fin m → ℚ) (right : Fin n → ℚ) :
    rationalOuterProductProgram.run
        (List.ofFn left, List.ofFn right) =
      List.ofFn fun row : Fin m =>
        List.ofFn fun column : Fin n =>
          left row * right column := by
  rw [rationalOuterProductProgram_run, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  simp [Function.comp_def]

/-- Scaling the physical matrix agrees with coordinatewise scaling of
the finite matrix. -/
theorem rationalMatrixScaleProgram_finite
    {m n : ℕ} (scalar : ℚ)
    (A : Matrix (Fin m) (Fin n) ℚ) :
    rationalMatrixScaleProgram.run
        (scalar,
          List.ofFn fun row : Fin m =>
            List.ofFn (A row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn fun column : Fin n =>
          scalar * A row column := by
  rw [rationalMatrixScaleProgram_run, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  simp [Function.comp_def]

/-- The physical matrix row update is finite coordinatewise AXPY when
both matrix inputs have the displayed rectangular shape. -/
theorem rationalMatrixAxpyProgram_finite
    {m n : ℕ} (scalar : ℚ)
    (source target : Matrix (Fin m) (Fin n) ℚ) :
    rationalMatrixAxpyProgram.run
        ((scalar,
            List.ofFn fun row : Fin m =>
              List.ofFn (source row)),
          List.ofFn fun row : Fin m =>
            List.ofFn (target row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn fun column : Fin n =>
          target row column +
            scalar * source row column := by
  rw [rationalMatrixAxpyProgram_run,
    List.mapIdx_eq_ofFn]
  rw [List.map_ofFn]
  simp only [List.length_ofFn]
  apply List.ofFn_inj.mpr
  funext row
  simp only [Function.comp_apply]
  simpa using
    (rationalListAxpyProgram_ofFn
      scalar (source row) (target row))

end SymPlGH.Bridge
