module

public import SymPlGH.Complexity.Structured.BooleanAlternatingPivotStep
public import Mathlib.Data.List.SplitLengths

/-!
# Exact reshaping of row-major Boolean cell packets

The pivot packet writers emit one cell per physically generated
row-major matrix position. Their shrink programs split this flat
packet into rows of the original physical row count. The lemmas
below prove this reconstruction exactly, without a matrix-entry
default or an unencoded dimension parameter.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

private theorem splitLengths_flatten_uniform
    {α : Type*} (rows : List (List α)) (n : ℕ)
    (hrows : ∀ row ∈ rows, row.length = n) :
    (List.replicate rows.length n).splitLengths
      rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      have hrow : row.length = n :=
        hrows row (by simp)
      have htail : ∀ tail ∈ rows,
          tail.length = n := by
        intro tail htail
        exact hrows tail (by simp [htail])
      simp only [List.length_cons,
        List.replicate_succ, List.flatten_cons,
        List.splitLengths_cons]
      simp [hrow, ih htail]

/-- The row-major `n²` packet is reconstructed as the expected
physical list of `n` rows, each with `n` cells. -/
theorem boolean_square_split_all_positions
    (matrix : BooleanMatrix)
    (cell : BooleanMatrixPosition → Bool) :
    (List.replicate matrix.length matrix.length).splitLengths
      ((booleanAllPositions matrix).map cell) =
        (List.range matrix.length).map
          (fun i => (List.range matrix.length).map
            (fun j => cell (i, j))) := by
  let rows := (List.range matrix.length).map
    (fun i => (List.range matrix.length).map
      (fun j => cell (i, j)))
  have hrow : ∀ row ∈ rows,
      row.length = matrix.length := by
    intro row hmem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    simp
  have hlength : rows.length = matrix.length := by
    simp [rows]
  have hflat :
      (booleanAllPositions matrix).map cell =
        rows.flatten := by
    simp [booleanAllPositions, rows,
      List.flatMap_def,
      List.map_map, Function.comp_def]
  have hs := splitLengths_flatten_uniform rows
    matrix.length hrow
  rw [hlength] at hs
  simpa only [hflat, rows] using hs

end SymPlGH.Complexity.Structured
