module

public import SymPlGH.Problem.ActiveGraph
public import SymPlGH.Problem.Twin.TwinSplitNumberedGraph
public import SymPlGH.Statement.FiniteGraphCode

/-!
# Public active-vertex graph input

Removing isolated vertices gives another public plane graph input.
The value of the original graph is the active graph's value times one
colour-count factor for each removed vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- The public code obtained by restricting to incident vertices and
numbering the retained finite graph. -/
def activePlaneInput (input : PlaneGraphInput) :
    PlaneGraphInput :=
  let G := input.val.toGraph (Classical.choose input.property)
  (activeGraph G).finitePlaneInput
    (activeGraph_isPlane G (Classical.choose_spec input.property))

/-- Active restriction preserves the complete ordered edge-occurrence count. -/
@[simp] theorem activePlaneInput_edges_length
    (input : PlaneGraphInput) :
    (activePlaneInput input).val.edges.length =
      input.val.edges.length := by
  change
    ((activeGraph
      (input.val.toGraph (Classical.choose input.property))).finiteCode).edges.length =
      input.val.edges.length
  simp

/-- Surjectivity of the endpoint map survives bijective vertex and
edge numbering. -/
theorem endVertex_surjective_relabel
    {V V' E E' : Type} (G : MultiGraph V E)
    (vertices : V ≃ V') (edges : E ≃ E')
    (hinc : Function.Surjective (endVertex G)) :
    Function.Surjective
      (endVertex (G.relabel vertices edges)) := by
  intro vertex
  obtain ⟨⟨edge, side⟩, hvertex⟩ :=
    hinc (vertices.symm vertex)
  refine ⟨(edges edge, side), ?_⟩
  cases side with
  | false =>
    change G.src edge = vertices.symm vertex at hvertex
    simp [endVertex, MultiGraph.relabel, hvertex]
  | true =>
    change G.dst edge = vertices.symm vertex at hvertex
    simp [endVertex, MultiGraph.relabel, hvertex]

/-- One factor of `q` for each deleted isolate is the exact
correction from the active public GH value to the original value. -/
theorem value_eq_activePlaneInput
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    value P input =
      (q : P.field.K) ^
        Fintype.card
          {v : Fin input.val.vertices //
            ¬GraphIncident
              (input.val.toGraph
                (Classical.choose input.property)) v} *
        value P (activePlaneInput input) := by
  let G := input.val.toGraph (Classical.choose input.property)
  have hfactor := labelledMultigraphValue_isolate_factor G
    (fun _ => P.interaction.table)
  have hactive :
      labelledMultigraphValue (activeGraph G)
        (fun _ => P.interaction.table) =
        value P (activePlaneInput input) := by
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
  change labelledMultigraphValue G (fun _ => P.interaction.table) =
    (q : P.field.K) ^ _ * value P (activePlaneInput input)
  rw [← hactive]
  simpa only [Fintype.card_fin] using hfactor

end SymPlGH.GHStatement
