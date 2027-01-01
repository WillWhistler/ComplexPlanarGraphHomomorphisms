module

public import SymPlGH.Problem.Public.PublicActiveLocalCodeProgram
public import SymPlGH.Problem.ActivePublicInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Ordered endpoints of the public-to-local graph compiler

The local checked graph code has the public vertex count and the same
ordered edge occurrences. This aligns the source-paid active printer
with the graph used by the semantic active restriction.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Problem.GraphMatrix
open Classical

/-- The public graph's endpoint row, with range proofs supplied by the
input's validity promise. -/
def publicEndpointRow (input : PlaneGraphInput) :
    List (Fin input.val.vertices × Fin input.val.vertices) :=
  List.ofFn fun edge : Fin input.val.edges.length =>
    ((input.val.toGraph (Classical.choose input.property)).src edge,
      (input.val.toGraph (Classical.choose input.property)).dst edge)

/-- The source-paid one-matrix compiler retains the public vertex count
and ordered endpoint row exactly. -/
theorem PlaneGraphInput.toLocalGraphCode_eq_ofEdges
    (input : PlaneGraphInput) :
    PlaneGraphInput.toLocalGraphCode input =
      ofEdges input.val.vertices (publicEndpointRow input) := by
  apply Subtype.ext
  rw [PlaneGraphInput.toLocalGraphCode,
    oneMatrixGraphQueryProgram_run, oneMatrixGraphQuery,
    MixedCode.toLocalCode_val]
  apply SymPlGH.Problem.CSP.RawInstance.ext
  · rfl
  · simp [publicEndpointRow, MixedCode.rawGraph,
      PlaneGraphInput.toOneMatrixSource,
      PlaneGraphInput.toPlanarHomMixedInput,
      GraphCode.toPlanarHomMixedCode,
      GraphCode.toGraph, ofEdges,
      List.map_ofFn, List.map_map, Function.comp_def]
    exact (List.ofFn_getElem_eq_map input.val.edges
      (fun edge : ℕ × ℕ =>
        ({ label := 0, scope := [edge.1, edge.2] } :
          SymPlGH.Problem.CSP.RawConstraint))).symm

/-- The public endpoint row has one entry per edge. -/
@[simp] theorem publicEndpointRow_length (input : PlaneGraphInput) :
    (publicEndpointRow input).length = input.val.edges.length := by
  simp [publicEndpointRow]

/-- The local compiler's checked edge row is precisely the public
graph's endpoint row. -/
theorem PlaneGraphInput.edgesOfCode_toLocalGraphCode
    (input : PlaneGraphInput) :
    edgesOfCode (PlaneGraphInput.toLocalGraphCode input) =
      publicEndpointRow input := by
  have hcode := PlaneGraphInput.toLocalGraphCode_eq_ofEdges input
  have hnat := congrArg
    (fun code : Code =>
      (edgesOfCode code).map fun edge =>
        (edge.1.val, edge.2.val)) hcode
  have hinj : Function.Injective
      (fun edge : Fin input.val.vertices × Fin input.val.vertices =>
        (edge.1.val, edge.2.val)) := by
    intro first second heq
    apply Prod.ext
    · exact Fin.ext (congrArg Prod.fst heq)
    · exact Fin.ext (congrArg Prod.snd heq)
  apply (List.map_injective_iff.mpr hinj)
  convert hnat using 1
  · rfl
  · exact (congrArg
      (List.map (fun edge : Fin input.val.vertices ×
        Fin input.val.vertices => (edge.1.val, edge.2.val)))
      (edgesOfCode_ofEdges (publicEndpointRow input))).symm

/-- The checked local writer retains the declared public vertex count. -/
theorem PlaneGraphInput.toLocalGraphCode_vertexCount
    (input : PlaneGraphInput) :
    (PlaneGraphInput.toLocalGraphCode input).val.variableCount =
      input.val.vertices := by
  have h := congrArg
    (fun code : Code => code.val.variableCount)
    (PlaneGraphInput.toLocalGraphCode_eq_ofEdges input)
  exact h

/-- The active-vertex tests in the public and local graph models agree. -/
theorem graphIncident_iff_publicEndpointRow
    (input : PlaneGraphInput) (vertex : Fin input.val.vertices) :
    GraphIncident
      (input.val.toGraph (Classical.choose input.property)) vertex ↔
    IncidentToEdge (publicEndpointRow input) vertex := by
  constructor
  · rintro ⟨edge, hsrc | hdst⟩
    · refine ⟨_, List.mem_ofFn.mpr ⟨edge, rfl⟩, Or.inl ?_⟩
      exact hsrc.symm
    · refine ⟨_, List.mem_ofFn.mpr ⟨edge, rfl⟩, Or.inr ?_⟩
      exact hdst.symm
  · rintro ⟨edge, hedge, hleft | hright⟩
    · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hedge
      exact ⟨index, Or.inl hleft.symm⟩
    · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hedge
      exact ⟨index, Or.inr hright.symm⟩

/-- The public active relation is exactly the one read by the
source-paid local printer. -/
theorem graphIncident_iff_localActive
    (input : PlaneGraphInput) (vertex : Fin input.val.vertices) :
    GraphIncident
      (input.val.toGraph (Classical.choose input.property)) vertex ↔
    vertex ∈ activeVertices
      (edgesOfCode (PlaneGraphInput.toLocalGraphCode input)) := by
  simp only [PlaneGraphInput.edgesOfCode_toLocalGraphCode]
  exact (graphIncident_iff_publicEndpointRow input vertex).trans
    (mem_activeVertices_iff (publicEndpointRow input) vertex).symm

/-- The source-paid isolate printer returns the exact number of
public vertices absent from every edge endpoint. -/
theorem publicActiveIsolateCountProgram_eq_public
    (input : PlaneGraphInput) :
    publicActiveIsolateCountProgram.run input =
      Fintype.card
        {vertex : Fin input.val.vertices //
          ¬GraphIncident
            (input.val.toGraph
              (Classical.choose input.property)) vertex} := by
  rw [publicActiveIsolateCountProgram_run,
    printedIsolateCountProgram_eq_card]
  exact Fintype.card_congr
    (Equiv.subtypeEquivRight (fun vertex =>
      (graphIncident_iff_localActive input vertex).not.symm))

end SymPlGH.GHStatement
