module

public import SymPlGH.Problem.Public.PublicLocalCodeAlignment
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveVertexPrintedCode

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Relabelling the public active graph to the ordered active printer

The public restriction and the source-paid printer retain the same edge
occurrences. Their vertex numbers differ: the printer uses the position in
the filtered old-vertex list. The equivalences below identify these graphs.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Problem.GraphMatrix
open Classical

/-- The retained public vertices, numbered in the printer's explicit order. -/
def publicActiveVertexEquiv (input : PlaneGraphInput) :
    {vertex : Fin input.val.vertices //
      GraphIncident
        (input.val.toGraph (Classical.choose input.property)) vertex} ≃
      Fin (printedActiveVertices (publicEndpointRow input)).length :=
  (Equiv.subtypeEquivRight (fun vertex =>
    (graphIncident_iff_publicEndpointRow input vertex).trans
      (mem_activeVertices_iff (publicEndpointRow input) vertex).symm)).trans
    (printedActiveEquiv (publicEndpointRow input))

/-- The active printer retains each original edge occurrence in its
original list position. -/
def publicActiveEdgeEquiv (input : PlaneGraphInput) :
    Fin input.val.edges.length ≃
      Fin (printedActiveEdges (publicEndpointRow input)).length :=
  (finCongr (publicEndpointRow_length input).symm).trans
    (finCongr (by simp [printedActiveEdges]))

/-- The active edge equivalence keeps edge indices. -/
@[simp] theorem publicActiveEdgeEquiv_val
    (input : PlaneGraphInput) (edge : Fin input.val.edges.length) :
    (publicActiveEdgeEquiv input edge).val = edge.val := rfl

/-- The graph read from the active printer's ordered typed edge row. -/
def publicPrintedActiveGraph (input : PlaneGraphInput) :
    MultiGraph
      (Fin (printedActiveVertices (publicEndpointRow input)).length)
      (Fin (printedActiveEdges (publicEndpointRow input)).length) where
  src edge := ((printedActiveEdges (publicEndpointRow input)).get edge).1
  dst edge := ((printedActiveEdges (publicEndpointRow input)).get edge).2

private theorem printedActiveEdges_getElem
    {n : ℕ} (edges : List (Fin n × Fin n))
    (index : ℕ) (hindex : index < edges.length) :
    (printedActiveEdges edges)[index]'(by
      simpa [printedActiveEdges] using hindex) =
      (printedActiveEquiv edges
          ⟨(edges[index]'hindex).1,
            edge_left_active edges (edges[index]'hindex)
              (List.getElem_mem hindex)⟩,
       printedActiveEquiv edges
          ⟨(edges[index]'hindex).2,
            edge_right_active edges (edges[index]'hindex)
              (List.getElem_mem hindex)⟩) := by
  simp [printedActiveEdges, List.getElem_map, List.getElem_attach]

private theorem publicEndpointRow_getElem
    (input : PlaneGraphInput)
    (index : ℕ) (hindex : index < input.val.edges.length) :
    (publicEndpointRow input)[index]'(by simpa using hindex) =
      ((input.val.toGraph (Classical.choose input.property)).src
          ⟨index, hindex⟩,
        (input.val.toGraph (Classical.choose input.property)).dst
          ⟨index, hindex⟩) := by
  simp [publicEndpointRow, List.getElem_ofFn]

/-- The ordered active printer is the public active graph with an explicit
vertex numbering; edge occurrences keep their original positions. -/
theorem publicPrintedActiveGraph_eq_relabel
    (input : PlaneGraphInput) :
    publicPrintedActiveGraph input =
      (activeGraph
        (input.val.toGraph (Classical.choose input.property))).relabel
          (publicActiveVertexEquiv input)
          (publicActiveEdgeEquiv input) := by
  apply congrArg₂ MultiGraph.mk
  · funext edge
    obtain ⟨index, rfl⟩ :=
      (publicActiveEdgeEquiv input).surjective edge
    apply Fin.ext
    have hrow := publicEndpointRow_getElem input index.val index.isLt
    have hprinted := printedActiveEdges_getElem
      (publicEndpointRow input) index.val (by simp)
    simp only [Equiv.symm_apply_apply, activeGraph, publicActiveEdgeEquiv_val,
      List.get_eq_getElem] at *
    rw [hprinted]
    apply congrArg (fun vertex :
      {vertex : Fin input.val.vertices //
        vertex ∈ activeVertices (publicEndpointRow input)} =>
      (printedActiveEquiv (publicEndpointRow input) vertex).val)
    exact Subtype.ext (congrArg Prod.fst hrow)
  · funext edge
    obtain ⟨index, rfl⟩ :=
      (publicActiveEdgeEquiv input).surjective edge
    apply Fin.ext
    have hrow := publicEndpointRow_getElem input index.val index.isLt
    have hprinted := printedActiveEdges_getElem
      (publicEndpointRow input) index.val (by simp)
    simp only [Equiv.symm_apply_apply, activeGraph, publicActiveEdgeEquiv_val,
      List.get_eq_getElem] at *
    rw [hprinted]
    apply congrArg (fun vertex :
      {vertex : Fin input.val.vertices //
        vertex ∈ activeVertices (publicEndpointRow input)} =>
      (printedActiveEquiv (publicEndpointRow input) vertex).val)
    exact Subtype.ext (congrArg Prod.snd hrow)

/-- The source-paid active printer's edge row is the ordered row of the
public printed active graph. -/
theorem publicActiveLocalCodeProgram_edgesOfCode
    (input : PlaneGraphInput) :
    (edgesOfCode (publicActiveLocalCodeProgram.run input)).map
      (fun edge => (edge.1.val, edge.2.val)) =
    (printedActiveEdges (publicEndpointRow input)).map
      (fun edge => (edge.1.val, edge.2.val)) := by
  rw [publicActiveLocalCodeProgram_run, printedActiveCode_edges]
  rw [PlaneGraphInput.toLocalGraphCode_eq_ofEdges]
  change (printedActiveEdges
      (edgesOfCode (ofEdges input.val.vertices
        (publicEndpointRow input)))).map
      (fun edge => (edge.1.val, edge.2.val)) = _
  exact congrArg
    (fun edges : List (Fin input.val.vertices × Fin input.val.vertices) =>
      (printedActiveEdges edges).map
        (fun edge => (edge.1.val, edge.2.val)))
    (edgesOfCode_ofEdges (publicEndpointRow input))

/-- The source-paid active printer's vertex count is the length of the
explicit filtered old-vertex list. -/
theorem publicActiveLocalCodeProgram_vertexCount
    (input : PlaneGraphInput) :
    (publicActiveLocalCodeProgram.run input).val.variableCount =
      (printedActiveVertices (publicEndpointRow input)).length := by
  rw [publicActiveLocalCodeProgram_run]
  change (printedActiveVertices
      (edgesOfCode (PlaneGraphInput.toLocalGraphCode input))).length = _
  rw [PlaneGraphInput.edgesOfCode_toLocalGraphCode]

/-- The graph represented by the ordered active printer is plane. -/
theorem publicPrintedActiveGraph_isPlane
    (input : PlaneGraphInput) :
    (publicPrintedActiveGraph input).IsPlane := by
  rw [publicPrintedActiveGraph_eq_relabel]
  exact (activeGraph_isPlane _
    (Classical.choose_spec input.property)).relabel
      (publicActiveVertexEquiv input)
      (publicActiveEdgeEquiv input)

/-- The ordered active graph has the same value as the independently
numbered public active input. -/
theorem publicPrintedActiveGraph_value
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    labelledMultigraphValue (publicPrintedActiveGraph input)
        (fun _ => P.interaction.table) =
      value P (activePlaneInput input) := by
  let G := input.val.toGraph (Classical.choose input.property)
  rw [publicPrintedActiveGraph_eq_relabel]
  calc
    _ = labelledMultigraphValue (activeGraph G)
        (fun _ => P.interaction.table) := by
      exact labelledMultigraphValue_relabel
        (activeGraph G) (fun _ => P.interaction.table)
        (publicActiveVertexEquiv input)
        (publicActiveEdgeEquiv input)
    _ = value P (activePlaneInput input) := by
      change labelledMultigraphValue (activeGraph G)
          (fun _ => P.interaction.table) =
        labelledMultigraphValue
          ((activeGraph G).finiteCode.toGraph
            (Classical.choose (activePlaneInput input).property))
          (fun _ => P.interaction.table)
      rw [(activeGraph G).finiteCode_toGraph]
      exact (labelledMultigraphValue_relabel
        (activeGraph G) (fun _ => P.interaction.table)
        (Fintype.equivFin _)
        (activeGraph G).finiteCodeEdgeEquiv).symm

/-- Numeric public graph code for the explicitly numbered active graph. -/
def publicPrintedActiveCode (input : PlaneGraphInput) : GraphCode where
  vertices := (printedActiveVertices (publicEndpointRow input)).length
  edges := (printedActiveEdges (publicEndpointRow input)).map
    (fun edge => (edge.1.val, edge.2.val))

/-- Each printed endpoint lies in the printed active vertex range. -/
theorem publicPrintedActiveCode_valid (input : PlaneGraphInput) :
    (publicPrintedActiveCode input).Valid := by
  intro edge
  rcases edge with ⟨index, hindex⟩
  simp [publicPrintedActiveCode, GraphCode.Valid,
    List.get_eq_getElem, List.getElem_map] at *

/-- Original edge occurrences and the public numeric code edge positions
are in bijection without reordering. -/
def publicPrintedActiveCodeEdgeEquiv (input : PlaneGraphInput) :
    Fin (printedActiveEdges (publicEndpointRow input)).length ≃
      Fin (publicPrintedActiveCode input).edges.length :=
  finCongr (by simp [publicPrintedActiveCode])

/-- The printed active edge equivalence keeps edge indices. -/
@[simp] theorem publicPrintedActiveCodeEdgeEquiv_val
    (input : PlaneGraphInput)
    (edge : Fin (printedActiveEdges (publicEndpointRow input)).length) :
    (publicPrintedActiveCodeEdgeEquiv input edge).val = edge.val := rfl

/-- Reading the numeric code only casts the ordered edge index type. -/
theorem publicPrintedActiveCode_toGraph
    (input : PlaneGraphInput) :
    (publicPrintedActiveCode input).toGraph
        (publicPrintedActiveCode_valid input) =
      (publicPrintedActiveGraph input).relabel
        (Equiv.refl _)
        (publicPrintedActiveCodeEdgeEquiv input) := by
  apply congrArg₂ MultiGraph.mk
  · funext edge
    obtain ⟨index, rfl⟩ :=
      (publicPrintedActiveCodeEdgeEquiv input).surjective edge
    apply Fin.ext
    simp [GraphCode.toGraph, publicPrintedActiveCode,
      publicPrintedActiveGraph,
      List.get_eq_getElem, List.getElem_map]
    all_goals rfl
  · funext edge
    obtain ⟨index, rfl⟩ :=
      (publicPrintedActiveCodeEdgeEquiv input).surjective edge
    apply Fin.ext
    simp [GraphCode.toGraph, publicPrintedActiveCode,
      publicPrintedActiveGraph,
      List.get_eq_getElem, List.getElem_map]
    all_goals rfl

/-- The ordered printer's numeric code is an official plane graph input. -/
def publicPrintedActivePlaneInput
    (input : PlaneGraphInput) : PlaneGraphInput := by
  refine ⟨publicPrintedActiveCode input,
    publicPrintedActiveCode_valid input, ?_⟩
  rw [publicPrintedActiveCode_toGraph]
  exact (publicPrintedActiveGraph_isPlane input).relabel
    (Equiv.refl _) (publicPrintedActiveCodeEdgeEquiv input)

/-- Every vertex retained by the ordered printer has an incident edge. -/
theorem publicPrintedActiveGraph_noIsolates
    (input : PlaneGraphInput) :
    Function.Surjective
      (endVertex (publicPrintedActiveGraph input)) := by
  rw [publicPrintedActiveGraph_eq_relabel]
  exact endVertex_surjective_relabel
    (activeGraph
      (input.val.toGraph (Classical.choose input.property)))
    (publicActiveVertexEquiv input)
    (publicActiveEdgeEquiv input)
    (activeGraph_noIsolates _)

/-- The source-paid public active input satisfies the positive-incidence
hypothesis of the physical twin-splitting construction. -/
theorem publicPrintedActivePlaneInput_noIsolates
    (input : PlaneGraphInput) :
    Function.Surjective
      (endVertex
        ((publicPrintedActivePlaneInput input).val.toGraph
          (Classical.choose
            (publicPrintedActivePlaneInput input).property))) := by
  change Function.Surjective
    (endVertex
      ((publicPrintedActiveCode input).toGraph
        (Classical.choose
          (publicPrintedActivePlaneInput input).property)))
  rw [publicPrintedActiveCode_toGraph]
  exact endVertex_surjective_relabel
    (publicPrintedActiveGraph input)
    (Equiv.refl _)
    (publicPrintedActiveCodeEdgeEquiv input)
    (publicPrintedActiveGraph_noIsolates input)

/-- The official ordered active graph and the independent active
numbering have equal fixed-field values. -/
theorem publicPrintedActivePlaneInput_value
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    value P (publicPrintedActivePlaneInput input) =
      value P (activePlaneInput input) := by
  change labelledMultigraphValue
      ((publicPrintedActiveCode input).toGraph
        (Classical.choose (publicPrintedActivePlaneInput input).property))
      (fun _ => P.interaction.table) = _
  rw [publicPrintedActiveCode_toGraph]
  calc
    _ = labelledMultigraphValue (publicPrintedActiveGraph input)
        (fun _ => P.interaction.table) := by
      exact labelledMultigraphValue_relabel
        (publicPrintedActiveGraph input)
        (fun _ => P.interaction.table)
        (Equiv.refl _)
        (publicPrintedActiveCodeEdgeEquiv input)
    _ = _ := publicPrintedActiveGraph_value P input

/-- The costed active printer gives exactly the vertex count and numeric
edge list of the official ordered active input. -/
theorem publicPrintedActiveCode_eq_localNumeric
    (input : PlaneGraphInput) :
    publicPrintedActiveCode input =
      { vertices :=
          (publicActiveLocalCodeProgram.run input).val.variableCount
        edges :=
          (edgesOfCode (publicActiveLocalCodeProgram.run input)).map
            (fun edge => (edge.1.val, edge.2.val)) } := by
  apply congrArg₂ GraphCode.mk
  · exact (publicActiveLocalCodeProgram_vertexCount input).symm
  · exact (publicActiveLocalCodeProgram_edgesOfCode input).symm

/-- The isolate counter supplies the exact correction for the source-paid
ordered active plane input. -/
theorem value_eq_publicPrintedActivePlaneInput
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    value P input =
      (q : P.field.K) ^
        (publicActiveIsolateCountProgram.run input) *
      value P (publicPrintedActivePlaneInput input) := by
  rw [publicPrintedActivePlaneInput_value,
    publicActiveIsolateCountProgram_eq_public]
  exact value_eq_activePlaneInput P input

end SymPlGH.GHStatement
