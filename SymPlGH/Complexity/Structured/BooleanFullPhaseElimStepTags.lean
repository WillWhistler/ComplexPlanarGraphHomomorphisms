module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimInvariant
public import SymPlGH.Complexity.Structured.BooleanFullPhasePivotCorrect

/-!
# Exact tags appended by a successful physical pivot

The one-step machine reads its selected pivot tags from the original
phase row. For canonical `List.ofFn` inputs, the appended tags are
exactly those at the selected finite indices.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- A selected diagonal pivot appends precisely its old unary tag
and installs the checked diagonal-shrink table. -/
theorem booleanFullPhaseElimStep_diagonal_tags
    {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (accum : List (Fin 4) × List (Fin 4 × Fin 4))
    (pivot : Fin n)
    (hselected :
      (booleanFullDiagonalShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
            some (pivot.val, pivot.val)) :
    booleanFullPhaseElimStep
      ((booleanMatrixOfFn matrix,
        List.ofFn phases), accum) =
      ((booleanFullDiagonalShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).2,
        (accum.1 ++ [phases pivot], accum.2)) := by
  let table : BooleanFullPhaseBranchInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  have hdiag : booleanFullPhaseDiagonalFound table =
      true :=
    (booleanFullPhaseDiagonalFound_iff table).mpr
      ⟨(pivot.val, pivot.val), by simpa [table] using hselected⟩
  have hbranch :
      (booleanFullPhaseBranchShrink table).2.1 =
        some (pivot.val, pivot.val) := by
    simp [booleanFullPhaseBranchShrink, hdiag,
      show (booleanFullDiagonalShrink table).1 =
        some (pivot.val, pivot.val) by
          simpa [table] using hselected]
  have hfound : booleanFullPhaseBranchPivotBit table =
      true :=
    (booleanFullPhaseBranchPivotBit_iff table).mpr
      ⟨(pivot.val, pivot.val), hbranch⟩
  simp [booleanFullPhaseElimStep, table, hfound,
    booleanFullPhaseBranchShrink, hdiag,
    hselected]

/-- A selected pair pivot with no diagonal branch appends precisely
its two old unary tags and installs the checked pair-shrink table. -/
theorem booleanFullPhaseElimStep_pair_tags
    {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (accum : List (Fin 4) × List (Fin 4 × Fin 4))
    (first second : Fin n)
    (hdiag : booleanFullPhaseDiagonalFound
      (booleanMatrixOfFn matrix,
        List.ofFn phases) = false)
    (hselected :
      (booleanFullPhasePairShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
            some (first.val, second.val)) :
    booleanFullPhaseElimStep
      ((booleanMatrixOfFn matrix,
        List.ofFn phases), accum) =
      ((booleanFullPhasePairShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).2,
        (accum.1,
          accum.2 ++ [(phases first, phases second)])) := by
  let table : BooleanFullPhaseBranchInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  have hbranch :
      (booleanFullPhaseBranchShrink table).2.1 =
        some (first.val, second.val) := by
    simp [booleanFullPhaseBranchShrink,
      show booleanFullPhaseDiagonalFound table =
        false by simpa [table] using hdiag,
      show (booleanFullPhasePairShrink table).1 =
        some (first.val, second.val) by
          simpa [table] using hselected]
  have hfound : booleanFullPhaseBranchPivotBit table =
      true :=
    (booleanFullPhaseBranchPivotBit_iff table).mpr
      ⟨(first.val, second.val), hbranch⟩
  simp [booleanFullPhaseElimStep, table, hfound,
    booleanFullPhaseBranchShrink, hdiag,
    hselected]

end SymPlGH.Complexity.Structured
