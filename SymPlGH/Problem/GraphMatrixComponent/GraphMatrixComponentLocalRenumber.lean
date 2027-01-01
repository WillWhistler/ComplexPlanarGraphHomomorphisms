module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentOutputSize

/-!
# Alignment of sorted-fiber and semantic component numberings

The original component code uses `Fintype.equivFin`; the source-paid
printer uses `idxOf` in the sorted fiber-origin list. Their code words
need not be literally equal. This module relates their ordered edge
occurrences by an explicit vertex equivalence and then uses graph-
matrix invariance under relabeling.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

variable {n d : ℕ} {K : Type*} [CommSemiring K]

/-- Graph-matrix values are invariant under an equivalence between
possibly differently named finite vertex carriers. -/
theorem value_ofEdges_vertexEquiv
    (M : Fin d → Fin d → K)
    {a b : ℕ} (σ : Fin a ≃ Fin b)
    (edges : List (Fin a × Fin a)) :
    value M (ofEdges b (edges.map fun edge =>
      (σ edge.1, σ edge.2))) =
      value M (ofEdges a edges) := by
  rw [value_ofEdges_eq_list, value_ofEdges_eq_list]
  let reindex : (Fin b → Fin d) ≃ (Fin a → Fin d) :=
    { toFun := fun assignment => assignment ∘ σ
      invFun := fun assignment => assignment ∘ σ.symm
      left_inv := by intro assignment; funext vertex; simp
      right_inv := by intro assignment; funext vertex; simp }
  apply Fintype.sum_equiv reindex
  intro assignment
  simp [reindex, edgeWeight, List.map_map, Function.comp_def]

/-- One typed occurrence after compact sorted-fiber renumbering. -/
def compactFiberEdge? (edges : List (Fin n × Fin n))
    (root : Fin n) (i : Fin edges.length) :
    Option (Fin (compactFiberVertices edges root).length ×
      Fin (compactFiberVertices edges root).length) :=
    let source := occurrenceSource edges i
    let target := occurrenceTarget edges i
    if hsource : edgeComponentRoot edges source = root then
      let htarget : edgeComponentRoot edges target = root :=
        (edgeComponentRoot_eq_on_occurrence edges i).symm.trans hsource
      some (compactFiberEquiv edges root ⟨source, hsource⟩,
        compactFiberEquiv edges root ⟨target, htarget⟩)
    else none

/-- The ordered edge list using printed sorted-fiber indices. -/
def compactFiberEdges (edges : List (Fin n × Fin n))
    (root : Fin n) :
    List (Fin (compactFiberVertices edges root).length ×
      Fin (compactFiberVertices edges root).length) :=
  (List.ofFn (fun i : Fin edges.length => i)).filterMap
    (compactFiberEdge? edges root)

/-- The explicit vertex permutation from old semantic local indices
to positions in the printed fiber-origin list. -/
noncomputable def semanticToCompactEquiv
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    Fin (Fintype.card (ComponentVertex edges root)) ≃
      Fin (compactFiberVertices edges root).length :=
  (componentVertexEquivFin edges root).symm.trans
    (compactFiberEquiv edges root)

/-- Mapping each semantic occurrence through the local permutation
gives exactly the printed ordered occurrence list. -/
theorem compactFiberEdges_eq_relabel
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    compactFiberEdges edges root =
      (componentEdges edges root).map fun edge =>
        (semanticToCompactEquiv edges root edge.1,
          semanticToCompactEquiv edges root edge.2) := by
  unfold compactFiberEdges componentEdges
  rw [List.map_filterMap]
  apply List.filterMap_congr rfl
  intro i _
  by_cases hsource : edgeComponentRoot edges
      (occurrenceSource edges i) = root
  · simp [compactFiberEdge?, componentEdge?, hsource,
      semanticToCompactEquiv]
  · simp [compactFiberEdge?, componentEdge?, hsource,
      semanticToCompactEquiv]

/-- The two local graph codes have the same matrix value despite
their possibly different literal vertex-number tables. -/
theorem value_compactFiberEdges_eq_componentCode
    (M : Fin d → Fin d → K)
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    value M (ofEdges (compactFiberVertices edges root).length
      (compactFiberEdges edges root)) =
        value M (componentCode edges root) := by
  rw [compactFiberEdges_eq_relabel, componentCode]
  exact value_ofEdges_vertexEquiv M
    (semanticToCompactEquiv edges root)
    (componentEdges edges root)

end SymPlGH.Problem.GraphMatrix
