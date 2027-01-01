module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveVertexCode
public import SymPlGH.Problem.GraphMatrix.GraphMatrixVertexCyclePathCode
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentLocalRenumber

/-!
# Ordered printing of the active-vertex graph

The semantic compact code numbers a finite set through an equivalence
to `Fin`. This module uses an explicit filtered list in old numeric
order. The two graph values agree through a vertex relabeling.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators Matrix

/-- Active old vertices in their original numeric order. -/
def printedActiveVertices {n : ℕ}
    (edges : List (Fin n × Fin n)) : List (Fin n) :=
  (List.ofFn (fun vertex : Fin n => vertex)).filter
    (fun vertex => edges.any fun edge =>
      decide (vertex = edge.1 ∨ vertex = edge.2))

/-- A vertex is active exactly when it is an endpoint of an edge. -/
@[simp] theorem mem_printedActiveVertices_iff {n : ℕ}
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    vertex ∈ printedActiveVertices edges ↔
      vertex ∈ activeVertices edges := by
  simp [printedActiveVertices, mem_activeVertices_iff,
    IncidentToEdge, List.any_eq_true]

/-- The printed active vertices are distinct. -/
theorem printedActiveVertices_nodup {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (printedActiveVertices edges).Nodup := by
  unfold printedActiveVertices
  exact List.Nodup.filter _
    (List.nodup_ofFn_ofInjective (fun _ _ h => h))

/-- An active vertex is numbered by its position in the filtered
ordered list. -/
def printedActiveEquiv {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    {vertex : Fin n // vertex ∈ activeVertices edges} ≃
      Fin (printedActiveVertices edges).length := by
  let hsub : {vertex : Fin n //
      vertex ∈ printedActiveVertices edges} ≃
      {vertex : Fin n // vertex ∈ activeVertices edges} :=
    { toFun := fun vertex =>
        ⟨vertex.val,
          (mem_printedActiveVertices_iff edges vertex.val).mp
            vertex.prop⟩
      invFun := fun vertex =>
        ⟨vertex.val,
          (mem_printedActiveVertices_iff edges vertex.val).mpr
            vertex.prop⟩
      left_inv := by intro vertex; cases vertex; rfl
      right_inv := by intro vertex; cases vertex; rfl }
  exact hsub.symm.trans
    (List.Nodup.getEquiv
      (printedActiveVertices edges)
      (printedActiveVertices_nodup edges)).symm

/-- The printer's numbered edge occurrences. -/
def printedActiveEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List (Fin (printedActiveVertices edges).length ×
      Fin (printedActiveVertices edges).length) :=
  edges.attach.map fun edge =>
    (printedActiveEquiv edges
      ⟨edge.1.1, edge_left_active edges edge.1 edge.2⟩,
     printedActiveEquiv edges
      ⟨edge.1.2, edge_right_active edges edge.1 edge.2⟩)

/-- Public graph code with the explicit ordered active carrier. -/
def printedActiveCode (source : Code) : Code :=
  ofEdges (printedActiveVertices (edgesOfCode source)).length
    (printedActiveEdges (edgesOfCode source))

/-- The edges of the printed active code are the printed active edges of the source. -/
@[simp] theorem printedActiveCode_edges (source : Code) :
    edgesOfCode (printedActiveCode source) =
      printedActiveEdges (edgesOfCode source) := by
  exact edgesOfCode_ofEdges _

end SymPlGH.Problem.GraphMatrix
