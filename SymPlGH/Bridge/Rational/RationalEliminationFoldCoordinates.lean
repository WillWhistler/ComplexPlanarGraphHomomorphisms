module

public import SymPlGH.Complexity.Structured.RationalMatrixEliminationCappedFold
public import Mathlib.Tactic.FieldSimp

/-!
# Coordinates throughout a physical elimination pass

The capped Gaussian machine checks matrix words after every target row.
These formulas describe the ordinary fold at those intermediate states.
The hypotheses keep target indices in range and distinct, and exclude the
source row from the target list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The actual one-row editor computes the coordinate Schur update.
The source pivot need not be one for this coordinate identity. -/
theorem rationalColumnEliminateRowProgram_coordinate
    (pivotColumn source target readColumn : ℕ)
    (rows : List (List ℚ))
    (htarget : target < rows.length)
    (hread : readColumn < (rows[target]?.getD []).length) :
    rationalRowCoordinate
      ((rationalColumnEliminateRowProgram.run
        (((pivotColumn, source), target), rows))[target]?.getD [])
      readColumn =
      rationalRowCoordinate (rows[target]?.getD []) readColumn -
        rationalRowCoordinate (rows[target]?.getD []) pivotColumn *
          rationalRowCoordinate (rows[source]?.getD []) readColumn := by
  have hread' : readColumn < rows[target].length := by
    simpa [List.getElem?_eq_getElem htarget] using hread
  rw [rationalColumnEliminateRowProgram_run,
    rationalMatrixAddRowProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem htarget]
  simp only [ite_true, Option.map_some, Option.getD_some]
  rw [rationalListAxpyProgram_run]
  unfold rationalRowCoordinate
  rw [List.getElem?_mapIdx,
    List.getElem?_eq_getElem hread']
  simp only [Option.map_some, Option.getD_some,
    List.getElem?_map]
  have hscale := rationalRowCoordinate_scale
    (-rationalRowCoordinate (rows[target]?.getD []) pivotColumn)
    (rows[source]?.getD []) readColumn
  unfold rationalRowCoordinate at hscale
  simp only [List.getElem?_map] at hscale
  simp only [List.getElem?_eq_getElem htarget, Option.getD_some] at hscale
  rw [hscale]
  ring

/-- A full prefix of distinct physical target edits leaves each visited
row equal to its one-step Schur update against the initial source row.
In particular, an earlier target is not edited again. -/
theorem rationalMatrixEliminationFold_visited_coordinate
    (pivotColumn source readRow readColumn : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (hnodup : targets.Nodup)
    (hsource : source ∉ targets)
    (hvisited : readRow ∈ targets)
    (hrow : readRow < rows.length)
    (hcolumn : readColumn < (rows[readRow]?.getD []).length) :
    rationalRowCoordinate
      (((foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn, source), rows), targets)).2)[readRow]?.getD [])
      readColumn =
      rationalRowCoordinate (rows[readRow]?.getD []) readColumn -
        rationalRowCoordinate (rows[readRow]?.getD []) pivotColumn *
          rationalRowCoordinate (rows[source]?.getD []) readColumn := by
  induction targets generalizing rows with
  | nil => simp at hvisited
  | cons target rest ih =>
      have htargetNotRest : target ∉ rest :=
        (List.nodup_cons.mp hnodup).1
      have hrestNodup : rest.Nodup :=
        (List.nodup_cons.mp hnodup).2
      have hsourceNe : source ≠ target := by
        intro heq
        subst target
        exact hsource (by simp)
      have hsourceRest : source ∉ rest := by
        intro hmem
        exact hsource (by simp [hmem])
      let edited := rationalColumnEliminateRowProgram.run
        (((pivotColumn, source), target), rows)
      have hsourceSame : edited[source]?.getD [] =
          rows[source]?.getD [] := by
        by_cases hsourceBound : source < rows.length
        · exact rationalColumnEliminateRowProgram_other_row
            pivotColumn source target source rows hsourceBound hsourceNe
        · have hlength := rationalColumnEliminateRowProgram_length
            pivotColumn source target rows
          change edited.length = rows.length at hlength
          have hsourceOut : rows.length ≤ source := by omega
          have hsourceOut' : edited.length ≤ source := by omega
          simp [List.getElem?_eq_none hsourceOut,
            List.getElem?_eq_none hsourceOut']
      by_cases hsame : readRow = target
      · subst readRow
        have htargetBound : target < edited.length := by
          rw [rationalColumnEliminateRowProgram_length]
          exact hrow
        have hrestNot : ∀ t ∈ rest, t ≠ target := by
          intro t ht heq
          subst t
          exact htargetNotRest ht
        change rationalRowCoordinate
          (((foldWords rationalMatrixEliminationStepProgram.run
            (((pivotColumn, source), edited), rest)).2)[target]?.getD [])
          readColumn = _
        rw [rationalMatrixEliminationFold_other_row
          pivotColumn source target edited rest htargetBound hrestNot]
        exact rationalColumnEliminateRowProgram_coordinate
          pivotColumn source target readColumn rows hrow hcolumn
      · have hrestVisited : readRow ∈ rest := by
          simpa [List.mem_cons, hsame] using hvisited
        have hreadSame : edited[readRow]?.getD [] =
            rows[readRow]?.getD [] :=
          rationalColumnEliminateRowProgram_other_row
            pivotColumn source target readRow rows hrow hsame
        have hreadBound : readRow < edited.length := by
          rw [rationalColumnEliminateRowProgram_length]
          exact hrow
        have hcolumn' : readColumn <
            (edited[readRow]?.getD []).length := by
          rw [hreadSame]
          exact hcolumn
        change rationalRowCoordinate
          (((foldWords rationalMatrixEliminationStepProgram.run
            (((pivotColumn, source), edited), rest)).2)[readRow]?.getD [])
          readColumn = _
        rw [ih edited hrestNodup hsourceRest hrestVisited
          hreadBound hcolumn', hreadSame, hsourceSame]

/-- The physical scale pass changes precisely its chosen row. -/
theorem rationalMatrixScaleRowProgram_source_coordinate
    (scalar : ℚ) (source readColumn : ℕ)
    (rows : List (List ℚ))
    (hsource : source < rows.length) :
    rationalRowCoordinate
      ((rationalMatrixScaleRowProgram.run
        ((scalar, source), rows))[source]?.getD []) readColumn =
      scalar * rationalRowCoordinate
        (rows[source]?.getD []) readColumn := by
  rw [rationalMatrixScaleRowProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem hsource]
  simp only [ite_true, Option.map_some, Option.getD_some]
  exact rationalRowCoordinate_scale scalar rows[source] readColumn

/-- Scaling a row leaves the other rows unchanged. -/
theorem rationalMatrixScaleRowProgram_other_row
    (scalar : ℚ) (source readRow : ℕ)
    (rows : List (List ℚ))
    (hrow : readRow < rows.length)
    (hne : readRow ≠ source) :
    (rationalMatrixScaleRowProgram.run
      ((scalar, source), rows))[readRow]?.getD [] =
      rows[readRow]?.getD [] := by
  rw [rationalMatrixScaleRowProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem hrow]
  simp [hne]

/-- A physical normalized pivot followed by any prefix of distinct
target-row eliminations gives a ratio of the original two-by-two and
one-by-one minors at every visited row. This is the first level of the
successive-minor invariant, including intermediate prefix states. -/
theorem rationalNormalizedEliminationFold_visited_minorRatio
    (pivotColumn source readRow readColumn : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (hnodup : targets.Nodup)
    (hsourceNot : source ∉ targets)
    (hvisited : readRow ∈ targets)
    (hsource : source < rows.length)
    (hrow : readRow < rows.length)
    (hcolumn : readColumn < (rows[readRow]?.getD []).length)
    (hpivot : rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn ≠ 0) :
    let a := rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn
    let b := rationalRowCoordinate
      (rows[source]?.getD []) readColumn
    let c := rationalRowCoordinate
      (rows[readRow]?.getD []) pivotColumn
    let d := rationalRowCoordinate
      (rows[readRow]?.getD []) readColumn
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, source), rows)
    rationalRowCoordinate
      (((foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn, source), scaled), targets)).2)[readRow]?.getD [])
      readColumn = (a * d - c * b) / a := by
  dsimp only
  let a := rationalRowCoordinate (rows[source]?.getD []) pivotColumn
  let b := rationalRowCoordinate (rows[source]?.getD []) readColumn
  let c := rationalRowCoordinate (rows[readRow]?.getD []) pivotColumn
  let d := rationalRowCoordinate (rows[readRow]?.getD []) readColumn
  let scaled := rationalMatrixScaleRowProgram.run ((a⁻¹, source), rows)
  have hscaledLength : scaled.length = rows.length :=
    rationalMatrixScaleRowProgram_length a⁻¹ source rows
  have hreadNe : readRow ≠ source := by
    intro heq
    subst readRow
    exact hsourceNot hvisited
  have hreadSame : scaled[readRow]?.getD [] =
      rows[readRow]?.getD [] :=
    rationalMatrixScaleRowProgram_other_row
      a⁻¹ source readRow rows hrow hreadNe
  have hscaledRead : readColumn <
      (scaled[readRow]?.getD []).length := by
    rw [hreadSame]
    exact hcolumn
  have hscaledSource : rationalRowCoordinate
      (scaled[source]?.getD []) readColumn = a⁻¹ * b := by
    exact rationalMatrixScaleRowProgram_source_coordinate
      a⁻¹ source readColumn rows hsource
  have hvisit := rationalMatrixEliminationFold_visited_coordinate
    pivotColumn source readRow readColumn scaled targets
      hnodup hsourceNot hvisited (by omega) hscaledRead
  rw [hreadSame, hscaledSource] at hvisit
  change _ = d - c * (a⁻¹ * b) at hvisit
  rw [hvisit]
  dsimp [a, b, c, d] at hpivot ⊢
  field_simp

/-- Algebraic transport of a bordered-minor invariant through one
normalized pivot. The identity `hborder` is the determinant identity
for a successful extension of a nonzero prefix minor. -/
theorem rationalMinorStep_fraction
    (D delta pivotNumerator sourceNumerator
      targetPivotNumerator targetNumerator
      nextNumerator : ℚ)
    (hD : D ≠ 0) (hdelta : delta ≠ 0)
    (hpivot : pivotNumerator ≠ 0)
    (hborder : pivotNumerator * targetNumerator -
      targetPivotNumerator * sourceNumerator =
        delta * nextNumerator) :
    ((pivotNumerator / (D * delta)) *
        (targetNumerator / (D * delta)) -
      (targetPivotNumerator / (D * delta)) *
        (sourceNumerator / (D * delta))) /
      (pivotNumerator / (D * delta)) =
      nextNumerator / (D * pivotNumerator) := by
  field_simp
  nlinarith [hborder]

/-- One actual physical target-edit prefix transports a supplied
bordered-minor invariant to the next successful pivot. The determinant
identity remains an explicit hypothesis, so this theorem can be used
with any concrete minor presentation satisfying it. -/
theorem rationalNormalizedEliminationFold_visited_minorStep
    (pivotColumn source readRow readColumn : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (D delta pivotNumerator sourceNumerator
      targetPivotNumerator targetNumerator nextNumerator : ℚ)
    (hnodup : targets.Nodup)
    (hsourceNot : source ∉ targets)
    (hvisited : readRow ∈ targets)
    (hsource : source < rows.length)
    (hrow : readRow < rows.length)
    (hcolumn : readColumn < (rows[readRow]?.getD []).length)
    (hD : D ≠ 0) (hdelta : delta ≠ 0)
    (hpivotNumerator : pivotNumerator ≠ 0)
    (hpp : rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn =
        pivotNumerator / (D * delta))
    (hpq : rationalRowCoordinate
      (rows[source]?.getD []) readColumn =
        sourceNumerator / (D * delta))
    (hip : rationalRowCoordinate
      (rows[readRow]?.getD []) pivotColumn =
        targetPivotNumerator / (D * delta))
    (hiq : rationalRowCoordinate
      (rows[readRow]?.getD []) readColumn =
        targetNumerator / (D * delta))
    (hborder : pivotNumerator * targetNumerator -
      targetPivotNumerator * sourceNumerator =
        delta * nextNumerator) :
    let a := rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, source), rows)
    rationalRowCoordinate
      (((foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn, source), scaled), targets)).2)[readRow]?.getD [])
      readColumn = nextNumerator / (D * pivotNumerator) := by
  dsimp only
  have hpivot : rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn ≠ 0 := by
    rw [hpp]
    exact div_ne_zero hpivotNumerator (mul_ne_zero hD hdelta)
  rw [rationalNormalizedEliminationFold_visited_minorRatio
    pivotColumn source readRow readColumn rows targets
      hnodup hsourceNot hvisited hsource hrow hcolumn hpivot]
  rw [hpp, hpq, hip, hiq]
  exact rationalMinorStep_fraction D delta pivotNumerator
    sourceNumerator targetPivotNumerator targetNumerator
      nextNumerator hD hdelta hpivotNumerator hborder

end SymPlGH.Bridge
