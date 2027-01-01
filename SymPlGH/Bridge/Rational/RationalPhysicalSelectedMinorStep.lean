module

public import SymPlGH.Bridge.Rational.RationalEliminationFoldCoordinates
public import SymPlGH.Core.SelectedFiniteBorderedMinorIdentity

/-!
# Physical pivot step as selected finite source minors

This connects an actual normalized Gaussian target-prefix fold to
selected `Fin k` minors of one rectangular rational matrix. The
selection maps are the same form accepted by the source-relative
minor bit bound. A full history invariant supplies the four current
entry hypotheses for each step and the row labels after swaps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Core

/-- Given the four current entries as ratios of selected source
minors, an actual physical prefix of target edits has the next
selected-minor ratio at every visited row. -/
theorem rational_physical_selected_minor_step
    {k m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (baseRows : Fin k → Fin m)
    (baseColumns : Fin k → Fin n)
    (extraRows : Fin 2 → Fin m)
    (extraColumns : Fin 2 → Fin n)
    (N : Matrix (Fin 2) (Fin 2) ℚ)
    (hN : N = rationalSelectedFiniteBorderedTable M
      baseRows baseColumns extraRows extraColumns)
    (scale : ℚ)
    (pivotColumn source readRow readColumn : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (hnodup : targets.Nodup)
    (hsourceNot : source ∉ targets)
    (hvisited : readRow ∈ targets)
    (hsource : source < rows.length)
    (hrow : readRow < rows.length)
    (hcolumn : readColumn < (rows[readRow]?.getD []).length)
    (hscale : scale ≠ 0)
    (hbase : (M.submatrix baseRows baseColumns).det ≠ 0)
    (hpivot : N 0 0 ≠ 0)
    (hpp : rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn =
        N 0 0 / (scale * (M.submatrix baseRows baseColumns).det))
    (hpq : rationalRowCoordinate
      (rows[source]?.getD []) readColumn =
        N 0 1 / (scale * (M.submatrix baseRows baseColumns).det))
    (hip : rationalRowCoordinate
      (rows[readRow]?.getD []) pivotColumn =
        N 1 0 / (scale * (M.submatrix baseRows baseColumns).det))
    (hiq : rationalRowCoordinate
      (rows[readRow]?.getD []) readColumn =
        N 1 1 / (scale * (M.submatrix baseRows baseColumns).det)) :
    let a := rationalRowCoordinate
      (rows[source]?.getD []) pivotColumn
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, source), rows)
    rationalRowCoordinate
      (((foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn, source), scaled), targets)).2)[readRow]?.getD [])
      readColumn =
      rationalSelectedFiniteDoubleMinor M
        baseRows baseColumns extraRows extraColumns /
        (scale * N 0 0) := by
  have hcross := rationalSelectedFiniteBorderedTable_cross
    M baseRows baseColumns extraRows extraColumns hbase
  dsimp only at hcross
  rw [← hN] at hcross
  exact rationalNormalizedEliminationFold_visited_minorStep
    pivotColumn source readRow readColumn rows targets
      scale (M.submatrix baseRows baseColumns).det
      (N 0 0) (N 0 1) (N 1 0) (N 1 1)
      (rationalSelectedFiniteDoubleMinor M
        baseRows baseColumns extraRows extraColumns)
      hnodup hsourceNot hvisited hsource hrow hcolumn
      hscale hbase hpivot hpp hpq hip hiq hcross

end SymPlGH.Bridge
