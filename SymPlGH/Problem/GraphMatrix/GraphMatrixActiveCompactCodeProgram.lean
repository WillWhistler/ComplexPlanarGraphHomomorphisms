module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveOriginsProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRawListProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentPrintedAlignment

/-!
# Source-paid compact graph code

The incidence scanner prints the active old vertices. The
raw component printer then renumbers every edge occurrence against
that list. All old edges survive because both endpoints are active.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Standard TM2 program for the raw ordered active-vertex graph. -/
noncomputable def activeRawCompactCodeProgram :
    Program Code RawInstance bitEncoding
      RawInstance.complexityBitEncoding :=
  rawCompactCodeProgram.comp
    (printedActiveOriginsProgram.fanout
      (RawInstance.constraintListProgram.comp checkedRawGraphProgram))

/-- `activeRawCompactCodeProgram` computes `rawCompactCode`. -/
@[simp] theorem activeRawCompactCodeProgram_run (source : Code) :
    activeRawCompactCodeProgram.run source =
      rawCompactCode
        ((printedActiveVertices (edgesOfCode source)).map Fin.val)
        source.val.constraints := by
  change rawCompactCode
    (printedActiveOriginsProgram.run source)
    source.val.constraints = _
  rw [printedActiveOriginsProgram_semantic]

/-- An active vertex's printed index is its position in the ordered
active-vertex row. -/
@[simp] theorem printedActiveEquiv_apply_val {n : ℕ}
    (edges : List (Fin n × Fin n))
    (vertex : {vertex : Fin n // vertex ∈ activeVertices edges}) :
    (printedActiveEquiv edges vertex).val =
      (printedActiveVertices edges).idxOf vertex.val := rfl

private theorem rawCompactEdge_active {n : ℕ}
    (edges : List (Fin n × Fin n))
    (edge : Fin n × Fin n) (hmem : edge ∈ edges) :
    rawCompactEdge ((printedActiveVertices edges).map Fin.val)
        (encodedEdge edge) =
      [encodedEdge
        (printedActiveEquiv edges
          ⟨edge.1, edge_left_active edges edge hmem⟩,
         printedActiveEquiv edges
          ⟨edge.2, edge_right_active edges edge hmem⟩)] := by
  let vertices := printedActiveVertices edges
  have hleft : edge.1 ∈ vertices :=
    (mem_printedActiveVertices_iff edges edge.1).mpr
      (edge_left_active edges edge hmem)
  have hright : edge.2 ∈ vertices :=
    (mem_printedActiveVertices_iff edges edge.2).mpr
      (edge_right_active edges edge hmem)
  have hleftRank :
      (vertices.map Fin.val).idxOf edge.1.val < vertices.length := by
    rw [idxOf_map_fin_val]
    exact List.idxOf_lt_length_of_mem hleft
  have hrightRank :
      (vertices.map Fin.val).idxOf edge.2.val < vertices.length := by
    rw [idxOf_map_fin_val]
    exact List.idxOf_lt_length_of_mem hright
  have hleftRank' : vertices.idxOf edge.1 < vertices.length := by
    simpa only [idxOf_map_fin_val] using hleftRank
  have hrightRank' : vertices.idxOf edge.2 < vertices.length := by
    simpa only [idxOf_map_fin_val] using hrightRank
  simp [rawCompactEdge, encodedEdge, vertices,
    hleftRank', hrightRank', idxOf_map_fin_val,
    printedActiveEquiv_apply_val]

/-- The raw printer's numbered edge row is the typed ordered active
edge row, encoded as binary constraints. -/
theorem rawCompactEdges_eq_printedActiveEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    ((edges.map encodedEdge).map
      (rawCompactEdge ((printedActiveVertices edges).map Fin.val))).flatten =
      (printedActiveEdges edges).map encodedEdge := by
  let origins := (printedActiveVertices edges).map Fin.val
  have hlist :
      (edges.map encodedEdge).map (rawCompactEdge origins) =
      edges.attach.map fun item =>
        rawCompactEdge origins (encodedEdge item.val) := by
    rw [List.map_map, ← List.attach_map_val]
    rfl
  rw [hlist]
  have hmap :
      (edges.attach.map fun item =>
        rawCompactEdge origins (encodedEdge item.val)) =
      (edges.attach.map fun item =>
        [encodedEdge
          (printedActiveEquiv edges
            ⟨item.val.1, edge_left_active edges item.val item.property⟩,
           printedActiveEquiv edges
            ⟨item.val.2, edge_right_active edges item.val item.property⟩)]) := by
    apply List.map_congr_left
    intro item _
    exact rawCompactEdge_active edges item.val item.property
  rw [hmap]
  unfold printedActiveEdges
  rw [List.map_map]
  induction edges.attach with
  | nil => rfl
  | cons head tail ih => simp [ih]

/-- The raw program's exact output word is the checked semantic
printed code with proof fields erased. -/
theorem activeRawCompactCodeProgram_eq_printedActiveCode
    (source : Code) :
    activeRawCompactCodeProgram.run source =
      (printedActiveCode source).val := by
  have hconstraints : source.val.constraints =
      (edgesOfCode source).map encodedEdge := by
    have h := congrArg
      (fun code : Code => code.val.constraints)
      (ofEdges_edgesOfCode source)
    change (edgesOfCode source).map encodedEdge =
      source.val.constraints at h
    exact h.symm
  rw [activeRawCompactCodeProgram_run, hconstraints]
  apply RawInstance.ext
  · simp [rawCompactCode, printedActiveCode, ofEdges]
  · change
      (((edgesOfCode source).map encodedEdge).map
        (rawCompactEdge
          ((printedActiveVertices (edgesOfCode source)).map
            Fin.val))).flatten =
        (printedActiveEdges (edgesOfCode source)).map encodedEdge
    exact rawCompactEdges_eq_printedActiveEdges _

/-- Public checked compact graph printer. The validation proof is
erased by the output encoding, so the raw printer supplies its exact
standard TM2 byte stream. -/
noncomputable def printedActiveCodeProgram :
    Program Code Code bitEncoding bitEncoding := by
  have hpoly : PolytimeComputable bitEncoding bitEncoding
      printedActiveCode := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := printedActiveCode)
      (raw := activeRawCompactCodeProgram.polytime)
    · intro _; rfl
    · intro source
      rw [activeRawCompactCodeProgram_eq_printedActiveCode]
      rfl
  exact Program.ofPolytime bitEncoding bitEncoding
    printedActiveCode hpoly

/-- The compact code program prints the active-vertex code of the source. -/
@[simp] theorem printedActiveCodeProgram_run (source : Code) :
    printedActiveCodeProgram.run source = printedActiveCode source := rfl

end SymPlGH.Problem.GraphMatrix
