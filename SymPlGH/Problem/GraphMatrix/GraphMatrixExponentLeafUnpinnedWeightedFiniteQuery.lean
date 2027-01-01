module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixEmptyPinProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafPinnedWeightedFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Empty-pin row-filter reduction to the ordinary graph oracle

When the source has no pins, the repeated-leaf graph and every
parallel-edge query also have no pins. The pinned weighted-value
reduction can therefore ask ordinary graph-matrix queries by erasing
the empty pin field from each checked query. This is a reduction for
the unpinned weighted source only.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix


open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev N_graphMatrixExponentLeafUnpinnedWeightedFiniteQuery := natBitEncoding
abbrev GraphMatrixExponentLeafUnpinnedWeightedFiniteQuery.NR := listBitEncoding N_graphMatrixExponentLeafUnpinnedWeightedFiniteQuery
open GraphMatrixExponentLeafUnpinnedWeightedFiniteQuery
private noncomputable abbrev Q (d : ℕ) :=
  pinnedGraphCodeBitEncoding d

/-- Erasing the empty pin field turns the pinned query row into an
ordinary graph query row. -/
noncomputable def unpinnedZeroNeighborWeightedQueryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (mapFramedList (pinnedGraphProjectGraphProgram d)).comp
    ((pinnedExponentLeafWeightedQueryProgram E).comp
      (emptyPinnedGraphProgram d))

/-- The unpinned query program applies the pinned query program with no pins. -/
@[simp] theorem unpinnedZeroNeighborWeightedQueryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (unpinnedZeroNeighborWeightedQueryProgram E).run source =
      ((pinnedExponentLeafWeightedQueryProgram E).run
        (pinnedGraphCodeOfRows source [])).map
          (fun query => query.val.1) := by
  simp only [unpinnedZeroNeighborWeightedQueryProgram,
    Program.comp_run, mapFramedList_run,
    emptyPinnedGraphProgram_run]
  apply List.map_congr_left
  intro query _
  exact pinnedGraphProjectGraphProgram_run query

/-- Recover the weighted source value from ordinary natural graph
answers by restoring the empty source pin field internally. -/
noncomputable def unpinnedZeroNeighborWeightedRecoveryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (Code × List ℕ) ℕ
      (prodBitEncoding bitEncoding NR) N_graphMatrixExponentLeafUnpinnedWeightedFiniteQuery := by
  let source := projectFirst bitEncoding NR
  let answers := projectSecond bitEncoding NR
  let pinned := (emptyPinnedGraphProgram d).comp source
  exact (pinnedExponentLeafWeightedRecoveryProgram E).comp
    (pinned.fanout answers)

/-- The unpinned recovery program applies the pinned recovery program with no pins. -/
@[simp] theorem unpinnedZeroNeighborWeightedRecoveryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) (answers : List ℕ) :
    (unpinnedZeroNeighborWeightedRecoveryProgram E).run
      (source, answers) =
      (pinnedExponentLeafWeightedRecoveryProgram E).run
        (pinnedGraphCodeOfRows source [], answers) := by
  simp [unpinnedZeroNeighborWeightedRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
