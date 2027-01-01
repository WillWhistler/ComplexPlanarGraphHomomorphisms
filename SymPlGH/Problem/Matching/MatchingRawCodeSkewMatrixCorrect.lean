module

public import SymPlGH.Problem.Matching.MatchingNumericWeightedEdgeCorrect

/-!
# Exact RawCode skew matrix producer

On every well-formed matching code of even vertex order, the public
standard TM2 producer prints the same doubly framed rows as the
proof-side reoriented skew adjacency matrix. This is the exact matrix
expected by the certified Pfaffian evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- The numeric weighted edges of a raw code are, for each right row in order, the weighted edge of
    that row against the left port table. -/
theorem numericMatchingWeightedEdges_rawCode_eq_ofFn
    {K : Type} [Field K]
    (code : RawCode)
    (weights : List K)
    (toggles : List Bool) :
    numericMatchingWeightedEdges
      code.toNumeric weights toggles =
      List.ofFn (fun edge : Fin code.right.length =>
        numericMatchingWeightedEdge
          (numericPortTable
            (code.left.map Row.toNumeric))
          weights toggles
          (edge.val,
            (code.right.get edge).toNumeric)) := by
  simp [numericMatchingWeightedEdges,
    RawCode.toNumeric, List.mapIdx_eq_ofFn,
    List.map_ofFn]
  rfl

/-- Every numeric cell sum is the corresponding reoriented finite-edge
skew adjacency entry. Parallel edges remain separately indexed. -/
theorem numericMatchingSkewCell_rawCode
    {K : Type} [Field K]
    {m : ℕ}
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (toggles : List Bool)
    (row column : Fin (2 * m)) :
    numericSkewCell (row.val, column.val)
      (numericMatchingWeightedEdges
        code.toNumeric weights toggles) =
      skewAdjacency
        (reorientEdges
          (allMatchingGraphEdges
            degrees weights code hcode hvertices)
          (fun edge => toggles[edge.val]?.getD false))
        row column := by
  rw [numericMatchingWeightedEdges_rawCode_eq_ofFn]
  simp only [numericSkewCell, List.map_ofFn,
    List.sum_ofFn, skewAdjacency]
  apply Finset.sum_congr rfl
  intro edge _
  exact numericMatchingWeightedEdge_term_eq_reoriented
    degrees weights code hcode hvertices
      toggles edge row column

/-- The public RawCode producer prints exactly the skew matrix used in
the planar signed Pfaffian certificate. -/
theorem rawCodeMatchingSkewRowsProgram_eq_skewAdjacency
    {d : ℕ} (P : Presentation d)
    {m : ℕ}
    (degrees : List ℕ) (weights : List P.K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (toggles : List Bool) :
    (rawCodeMatchingSkewRowsProgram P).run
        (code, (weights, toggles)) =
      presentationMatrixRows
        (skewAdjacency
          (reorientEdges
            (allMatchingGraphEdges
              degrees weights code hcode hvertices)
            (fun edge => toggles[edge.val]?.getD false))) := by
  rw [rawCodeMatchingSkewRowsProgram_run,
    hvertices]
  have hrange : List.range (2 * m) =
      List.ofFn (fun index : Fin (2 * m) => index.val) := by
    rw [List.ofFn_eq_map,
      List.map_coe_finRange_eq_range]
  rw [hrange]
  simp only [numericSkewRows, numericSkewRow,
    presentationMatrixRows, List.map_ofFn]
  apply congrArg List.ofFn
  funext row
  apply congrArg List.ofFn
  funext column
  exact numericMatchingSkewCell_rawCode
    degrees weights code hcode hvertices
      toggles row column

end SymPlGH.Problem.Matching
