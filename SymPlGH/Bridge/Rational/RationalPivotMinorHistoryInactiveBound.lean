module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistorySuccessful
public import SymPlGH.Complexity.Structured.RationalDivisionSize

/-!
# Uniform heights of rows passed by Gaussian pivots

Every new pivot row is normalized once and then leaves the active
suffix. Its entries are quotients of two previously active entries.
Earlier inactive rows are untouched by later suffix operations. A
single bound `6 * activeBudget + 3` therefore covers all inactive
rows at every successful pivot, with no growth in the pivot count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The rows passed by the pivots satisfy the uniform height bound. -/
def RationalPivotMinorHistory.InactiveBound
    {m w rank : ℕ} {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (_history : RationalPivotMinorHistory source rank rows)
    (bound : ℕ) : Prop :=
  ∀ row : Fin m, row.val < rank → ∀ column : Fin w,
    ratBitEncoding.size
      (rationalRowCoordinate
        (rows[row.val]?.getD []) column.val) ≤ bound

/-- A swap entirely within the active suffix preserves every
inactive coordinate and hence its numerical envelope. -/
theorem RationalPivotMinorHistory.swap_inactiveBound
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (first second : Fin m)
    (hfirst : rank ≤ first.val)
    (hsecond : rank ≤ second.val)
    (bound : ℕ)
    (hold : history.InactiveBound bound) :
    (history.swap first second hfirst hsecond).InactiveBound
      bound := by
  intro row hrow column
  have hswap : Equiv.swap first second row = row := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro heq
      subst row
      omega
    · intro heq
      subst row
      omega
  rw [rationalMatrixSwapRowsProgram_getD rows
    history.rowCount first second row, hswap]
  exact hold row hrow column

/-- An old inactive row is unchanged through source normalization
and any target prefix that does not contain it. -/
theorem rationalNormalizedEliminationFold_inactiveRow
    (pivotColumn source readRow : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (hrow : readRow < rows.length)
    (hsourceNe : readRow ≠ source)
    (hnot : readRow ∉ targets) :
    let a := rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, source), rows)
    let finalRows :=
      (foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn, source), scaled), targets)).2
    finalRows[readRow]?.getD [] = rows[readRow]?.getD [] := by
  dsimp only
  let a := rationalRowCoordinate
    (rows[source]?.getD []) pivotColumn
  let scaled := rationalMatrixScaleRowProgram.run
    ((a⁻¹, source), rows)
  have hscaled : readRow < scaled.length := by
    rw [rationalMatrixScaleRowProgram_length]
    exact hrow
  have hnot' : ∀ target ∈ targets, target ≠ readRow := by
    intro target htarget heq
    subst target
    exact hnot htarget
  rw [rationalMatrixEliminationFold_other_row
    pivotColumn source readRow scaled targets hscaled hnot']
  exact rationalMatrixScaleRowProgram_other_row
    a⁻¹ source readRow rows hrow hsourceNe

/-- The pivot source row remains fixed during suffix elimination.
Its post-normalization coordinate is the quotient of two pre-pivot
coordinates. -/
theorem rationalNormalizedEliminationFold_sourceCoordinate
    (pivotColumn source readColumn : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (hsource : source < rows.length)
    (hsourceNot : source ∉ targets) :
    let a := rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, source), rows)
    rationalRowCoordinate
      (((foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn, source), scaled), targets)).2)[source]?.getD [])
      readColumn =
      rationalRowCoordinate (rows[source]?.getD []) readColumn / a := by
  dsimp only
  let a := rationalRowCoordinate
    (rows[source]?.getD []) pivotColumn
  let scaled := rationalMatrixScaleRowProgram.run
    ((a⁻¹, source), rows)
  have hscaled : source < scaled.length := by
    rw [rationalMatrixScaleRowProgram_length]
    exact hsource
  have hnot : ∀ target ∈ targets, target ≠ source := by
    intro target htarget heq
    subst target
    exact hsourceNot htarget
  rw [rationalMatrixEliminationFold_source_row
    pivotColumn source scaled targets hscaled hnot]
  rw [rationalMatrixScaleRowProgram_source_coordinate
    a⁻¹ source readColumn rows hsource]
  dsimp [a]
  rw [div_eq_mul_inv]
  ring

/-- A single numerical envelope survives all successful pivots:
old inactive rows retain their entries, and the newly inactive
source row is a quotient of two bounded active entries. -/
theorem rationalPivotMinorHistory_successfulFold_inactiveBound
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w)
    (targets : List ℕ)
    (hsourceNot : start.val ∉ targets)
    (hafter : ∀ target ∈ targets, start.val < target)
    (activeBudget : ℕ)
    (hsourceBound : ∀ column : Fin w,
      ratBitEncoding.size
        (rationalRowCoordinate
          (rows[start.val]?.getD []) column.val) ≤
        activeBudget)
    (hold : history.InactiveBound
      (6 * activeBudget + 3)) :
    ∀ row : Fin m, row.val < rank + 1 →
      ∀ column : Fin w,
      let a := rationalRowCoordinate
        (rows[start.val]?.getD []) pivotColumn.val
      let scaled := rationalMatrixScaleRowProgram.run
        ((a⁻¹, start.val), rows)
      let finalRows :=
        (foldWords rationalMatrixEliminationStepProgram.run
          (((pivotColumn.val, start.val), scaled), targets)).2
      ratBitEncoding.size
        (rationalRowCoordinate
          (finalRows[row.val]?.getD []) column.val) ≤
        6 * activeBudget + 3 := by
  intro row hrow column
  dsimp only
  have hrowBound : row.val < rows.length := by
    rw [history.rowCount]
    exact row.isLt
  by_cases hOld : row.val < rank
  · have hsourceNe : row.val ≠ start.val := by omega
    have hnot : row.val ∉ targets := by
      intro hmem
      have hafter' := hafter row.val hmem
      omega
    rw [rationalNormalizedEliminationFold_inactiveRow
      pivotColumn.val start.val row.val rows targets
      hrowBound hsourceNe hnot]
    exact hold row hOld column
  · have heq : row = start := by
      apply Fin.ext
      omega
    subst row
    have hstartBound : start.val < rows.length := by
      rw [history.rowCount]
      exact start.isLt
    rw [rationalNormalizedEliminationFold_sourceCoordinate
      pivotColumn.val start.val column.val rows targets
      hstartBound hsourceNot]
    have hdiv := ratBitEncoding_size_div_le
      (rationalRowCoordinate
        (rows[start.val]?.getD []) column.val)
      (rationalRowCoordinate
        (rows[start.val]?.getD []) pivotColumn.val)
    have hleft := hsourceBound column
    have hright := hsourceBound pivotColumn
    omega

end SymPlGH.Bridge
