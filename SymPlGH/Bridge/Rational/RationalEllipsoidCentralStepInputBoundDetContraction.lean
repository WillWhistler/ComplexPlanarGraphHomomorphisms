module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepRawEntryBound
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepDetContraction

/-!
# Rounded determinant contraction from an input entry bound

Positive definiteness bounds the exact rank-one update by four times
the input shape's largest absolute entry. The determinant precision
budget can therefore be stated using the input shape alone.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- A physical central cut contracts its rounded determinant whenever
the printed grid pays for the determinant error using an entry bound
on the input shape. -/
theorem rationalEllipsoidCentralStepProgram_shape_det_contracts_of_input_bound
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
    (M : ℝ) (hM : 0 ≤ M)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤ M)
    (hbudget :
      let delta : ℝ :=
        1 / (2 : ℝ) ^ roundPrecision.length
      (n.factorial : ℝ) * n * delta *
          (1 + 4 * M + delta) ^ n ≤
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
  have hraw :=
    rationalEllipsoidCentralStep_raw_entry_abs_le_four
      shape normal hn hshape hnormal M hM hentry
  exact rationalEllipsoidCentralStepProgram_shape_det_contracts
    center shape normal sqrtPrecision roundPrecision
    hn hshape hnormal (4 * M) (by positivity)
    hraw hbudget

end SymPlGH.Bridge
