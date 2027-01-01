module

public import SymPlGH.Problem.Matching.MatchingRawCodeMaskedSkewProgram
public import SymPlGH.Problem.Matching.MatchingRawCodeSkewMatrixCorrect
public import SymPlGH.Problem.Matching.MatchingNumericMaskedSkewCorrect

/-!
# Masked RawCode matrix agrees with finite labelled-edge masking

The numeric zero-weight placeholder for a loop right row remains harmless
under either mask bit. On every non-loop row, the bit zeroes exactly the
same reoriented labelled edge as the proof-side `maskEdgeWeights` map.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

private theorem mapIdx_ofFn
    {α β : Type} {e : ℕ}
    (source : Fin e → α) (f : ℕ → α → β) :
    (List.ofFn source).mapIdx f =
      List.ofFn (fun row : Fin e => f row.val (source row)) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp [List.getElem_mapIdx]

/-- A cell of the numeric masked skew matrix built from a matching code equals the corresponding
    entry of the masked skew adjacency matrix of its graph. -/
theorem numericSkewCell_masked_rawCode
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (toggles keep : List Bool)
    (row column : Fin (2 * m)) :
    numericSkewCell (row.val, column.val)
      (numericMaskWeightedEdges
        (numericMatchingWeightedEdges
          code.toNumeric weights toggles) keep) =
      skewAdjacency
        (maskEdgeWeights
          (reorientEdges
            (allMatchingGraphEdges
              degrees weights code hcode hvertices)
            (fun edge => toggles[edge.val]?.getD false))
          (bitKeepFinset keep)) row column := by
  rw [numericMatchingWeightedEdges_rawCode_eq_ofFn]
  rw [numericMaskWeightedEdges, mapIdx_ofFn]
  simp only [numericSkewCell, List.map_ofFn,
    List.sum_ofFn, skewAdjacency]
  apply Finset.sum_congr rfl
  intro edge _
  cases hbit : keep[edge.val]?.getD false with
  | false =>
      simp [numericMaskWeightedEdge,
        numericSkewEdgeTerm, maskEdgeWeights,
        bitKeepFinset, hbit, edgeEntry]
  | true =>
      simpa [numericMaskWeightedEdge,
        maskEdgeWeights, bitKeepFinset, hbit]
        using numericMatchingWeightedEdge_term_eq_reoriented
          degrees weights code hcode hvertices
          toggles edge row column

/-- The masked skew rows are the rows of the skew adjacency matrix. -/
theorem rawCodeMatchingMaskedSkewRowsProgram_eq_skewAdjacency
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (degrees : List ℕ) (weights : List P.K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (toggles keep : List Bool) :
    (rawCodeMatchingMaskedSkewRowsProgram P).run
        ((code, (weights, toggles)), keep) =
      presentationMatrixRows
        (skewAdjacency
          (maskEdgeWeights
            (reorientEdges
              (allMatchingGraphEdges
                degrees weights code hcode hvertices)
              (fun edge => toggles[edge.val]?.getD false))
            (bitKeepFinset keep))) := by
  rw [rawCodeMatchingMaskedSkewRowsProgram_run,
    hvertices]
  have hrange : List.range (2 * m) =
      List.ofFn (fun index : Fin (2 * m) => index.val) := by
    rw [List.ofFn_eq_map,
      List.map_coe_finRange_eq_range]
  rw [hrange]
  simp only [numericMaskedSkewRows,
    numericSkewRows, numericSkewRow,
    presentationMatrixRows, List.map_ofFn]
  apply congrArg List.ofFn
  funext row
  apply congrArg List.ofFn
  funext column
  exact numericSkewCell_masked_rawCode
    degrees weights code hcode hvertices
      toggles keep row column

end SymPlGH.Problem.Matching
