module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixGlueSchedule
public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinProgram
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumListComponents
public import Mathlib.Tactic
public import SymPlGH.Source.Map.MapFiniteCornerJoinPredicateInvariant
public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinFoldProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringSouthColumnIndex
public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap
public import SymPlGH.Problem.Numbered.NumberedThreeColouringEastActiveWordNodup
public import SymPlGH.Problem.Numbered.NumberedThreeColouringCrossingBoundaryEmbedding
public import SymPlGH.Source.Map.MapFiniteCornerJoinFreshTarget
public import SymPlGH.Source.Map.MapFiniteCornerJoinBoundarySemiconjugacy
public import SymPlGH.Source.Permutation.PermutationFreshSwapFold
public import SymPlGH.Source.Permutation.PermutationMarkedWordErasure
public import SymPlGH.Problem.Numbered.NumberedThreeColouringSouthEastWestSquareLaws
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord
public import SymPlGH.Source.Permutation.PermutationMarkedWordDropSuffix
/-!
# Explicit row-major enumeration of physical east requests

The source-paid east packet has one segment for each grid row. Row
`r` contains exactly the consecutive gaps `0, …, r-2`. This
enumeration will identify the active-word state at each packet index.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open NumberedThreeColouringHalfMatrixSchedule

/-- Filtering `range n` by `index < bound` gives `range (min n bound)`. -/
theorem range_filter_lt (n bound : ℕ) :
    (List.range n).filter (fun index => decide (index < bound)) =
      List.range (min n bound) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases h : n < bound
      · have hmin : min (n + 1) bound = n + 1 := by omega
        have hminPrev : min n bound = n := by omega
        simp [h, hminPrev, List.range_succ]
      · have hmin : min (n + 1) bound = bound := by omega
        have hminPrev : min n bound = bound := by omega
        simp [h, hmin, hminPrev]

/-- The east joins are, row by row for rows below `n`, the joins from `(row, column)` to `(row,
    column + 1)` for `column < row - 1`. -/
theorem eastJoins_rowMajorEnumeration (n : ℕ) :
    eastJoins n =
      (List.range n).flatMap fun row =>
        (List.range (row - 1)).map fun column =>
          ((row, column), (row, column + 1)) := by
  unfold eastJoins halfMatrixCells
  simp only [List.filter_filter, List.filter_flatMap,
    List.filter_map, List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro row hrow
  have hrowLt : row < n := List.mem_range.mp hrow
  have hpred : ∀ column : ℕ,
      (decide (column + 1 < row) && decide (column < row)) =
        decide (column + 1 < row) := by
    intro column
    by_cases h : column + 1 < row
    · have hcol : column < row := by omega
      simp [h, hcol]
    · simp [h]
  simp only [Function.comp_def, east]
  simp only [hpred]
  have hfilter : (List.range n).filter
      (fun column => decide (column + 1 < row)) =
        List.range (row - 1) := by
    have heq : (fun column : ℕ => decide (column + 1 < row)) =
        (fun column : ℕ => decide (column < row - 1)) := by
      funext column
      by_cases h : column + 1 < row
      · have h' : column < row - 1 := by omega
        simp [h, h']
      · have h' : ¬column < row - 1 := by omega
        simp [h, h']
    rw [heq, range_filter_lt]
    congr 1
    omega
  rw [hfilter]

end SymPlGH.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
