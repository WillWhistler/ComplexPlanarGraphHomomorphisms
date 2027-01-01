module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentConvergence

/-!
# Canonical roots in the costed public graph-code label row

The semantic finite-vertex sweep is related here to the physical
framed list row and the checked binary-CSP graph code.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem.CSP

private def rawEdge {n : ℕ} (edge : Fin n × Fin n) : RawConstraint :=
  { label := 0, scope := [edge.1.val, edge.2.val] }

private theorem relaxComponentLabels_ofFn {n : ℕ}
    (labels : Fin n → Fin n) (edge : Fin n × Fin n) :
    relaxComponentLabels
        (List.ofFn (fun vertex : Fin n => (labels vertex).val))
        (rawEdge edge) =
      List.ofFn (fun vertex : Fin n =>
        (relaxVertexLabels labels edge vertex).val) := by
  apply List.ext_getElem
  · simp [relaxComponentLabels]
  · intro i hi hj
    have hin : i < n := by simpa [relaxComponentLabels] using hi
    simp only [relaxComponentLabels, rawEdge, List.getElem_set,
      List.getElem_ofFn, List.getElem?_ofFn, relaxVertexLabels] at *
    by_cases hfirst : edge.1.val = i <;>
      by_cases hsecond : edge.2.val = i <;>
      simp_all [Fin.ext_iff, eq_comm] <;>
      (have heq : edge.1 = edge.2 := Fin.ext hsecond
       simpa [heq])

private theorem range_eq_ofFn (n : ℕ) :
    List.range n = List.ofFn (fun vertex : Fin n => vertex.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem fold_relaxComponentLabels_ofFn {n : ℕ}
    (edges : List (Fin n × Fin n)) (labels : Fin n → Fin n) :
    (edges.map rawEdge).foldl relaxComponentLabels
        (List.ofFn (fun vertex : Fin n => (labels vertex).val)) =
      List.ofFn (fun vertex : Fin n =>
        (sweepVertexLabels edges labels vertex).val) := by
  induction edges generalizing labels with
  | nil => rfl
  | cons edge rest ih =>
      change (rest.map rawEdge).foldl relaxComponentLabels
          (relaxComponentLabels
            (List.ofFn (fun vertex : Fin n => (labels vertex).val))
            (rawEdge edge)) = _
      rw [relaxComponentLabels_ofFn]
      exact ih (relaxVertexLabels labels edge)

private theorem repeated_fold_eq_vertexLabelsAfter {n : ℕ}
    (edges : List (Fin n × Fin n)) (rounds : ℕ) :
    ((List.replicate rounds (edges.map rawEdge)).flatten).foldl
        relaxComponentLabels (List.range n) =
      List.ofFn (fun vertex : Fin n =>
        (vertexLabelsAfter edges rounds vertex).val) := by
  induction rounds with
  | zero => simpa [vertexLabelsAfter] using range_eq_ofFn n
  | succ rounds ih =>
      rw [List.replicate_succ', List.flatten_append,
        List.foldl_append]
      simp only [List.flatten_singleton]
      rw [ih]
      exact fold_relaxComponentLabels_ofFn edges
        (vertexLabelsAfter edges rounds)

/-- On a public graph code built from an ordered edge list, the
source-paid repeated-sweep machine returns the canonical component
root at every vertex index. -/
theorem rawRepeatedComponentLabels_ofEdges_eq_roots {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    rawRepeatedComponentLabels (ofEdges n edges).val =
      List.ofFn (fun vertex : Fin n =>
        (edgeComponentRoot edges vertex).val) := by
  change ((List.replicate (n * n) (edges.map rawEdge)).flatten).foldl
      relaxComponentLabels (List.range n) = _
  rw [repeated_fold_eq_vertexLabelsAfter]
  rw [vertexLabelsAfter_square_eq_componentRoot]

/-- The checked public graph code's exact costed label row is its
canonical component-root row. The equality uses the validator's
normal form, so loops, repeated edges and isolates remain present. -/
theorem repeatedComponentLabelsProgram_eq_componentRoots
    (code : Code) :
    repeatedComponentLabelsProgram.run code =
      List.ofFn (fun vertex : Fin code.val.variableCount =>
        (edgeComponentRoot (edgesOfCode code) vertex).val) := by
  rw [repeatedComponentLabelsProgram_run]
  calc
    rawRepeatedComponentLabels code.val =
        rawRepeatedComponentLabels
          (ofEdges code.val.variableCount (edgesOfCode code)).val :=
      congrArg (fun next : Code => rawRepeatedComponentLabels next.val)
        (ofEdges_edgesOfCode code).symm
    _ = _ := rawRepeatedComponentLabels_ofEdges_eq_roots
      (edgesOfCode code)

end SymPlGH.Problem.GraphMatrix
