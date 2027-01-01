module

public import SymPlGH.Problem.Fielded.FieldedComponentGraph
public import SymPlGH.Problem.ShoreRestrictionSplit
public import SymPlGH.Problem.Finite.FiniteGraphCodeDegree
public import PlanarHom.IncidenceEmbedding

/-!
# The printed component inherits the original plane drawing

The paid shore and edge orders give a relabeling of the closed
component. They also give a direct incidence embedding into the
input plane graph, preserving every retained curve.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PlaneInput

open PlanarCounting.Statement

variable (input : PlaneInput) (i : Fin input.completionComponentParts.length)

abbrev FieldedComponentGraphAlignment.S := input.completionComponentSelection i
open FieldedComponentGraphAlignment
abbrev code := input.numberedComponentCode i
abbrev FieldedComponentGraphAlignment.valid := input.numberedComponentCode_valid i
abbrev FieldedComponentGraphAlignment.G := (code input i).toGraph (valid input i)
abbrev FieldedComponentGraphAlignment.H := (S input i).code.toGraph (S input i).code_valid

/-- The printed graph is a literal incidence subgraph of the source. -/
def numberedComponentIncidences :
    PlanarHom.MultiGraph.IncidenceEmbedding (toPlanarHomGraph (G input i))
      (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))) where
  vertex := input.numberedComponentVertexLift i
  edge := input.numberedComponentEdgeLift i
  src_eq e := (input.numberedComponentVertexLift_src i e).symm
  dst_eq e := (input.numberedComponentVertexLift_dst i e).symm

/-- The computed table has the inherited plane drawing. -/
def numberedComponentPlaneInput : PlaneInput :=
  ⟨code input i,valid input i,fromPlanarHomGraph_isPlane
    ((input.numberedComponentIncidences i).planar
      (toPlanarHomGraph_planar (Classical.choose_spec input.property)))⟩

/-- Change the written left address to the abstract selection's local address. -/
def numberedComponentLeftEquiv : Fin (code input i).leftVertices ≃ Fin (S input i).code.leftVertices :=
  (input.componentLeftNumbering i).trans (S input i).leftNumbering.symm

/-- Change the written right address to the abstract selection's local address. -/
def numberedComponentRightEquiv : Fin (code input i).rightVertices ≃ Fin (S input i).code.rightVertices :=
  (input.componentRightNumbering i).trans (S input i).rightNumbering.symm

/-- Translate the written edge address without identifying repeated edges. -/
def numberedComponentEdgeEquiv : Fin (code input i).edges.length ≃ Fin (S input i).code.edges.length :=
  (input.numberedComponentEdge i).trans (S input i).edgeEquiv.symm

/-- The sites of a component, aligned with the original sites. -/
abbrev numberedComponentSiteEquiv :=
  Equiv.sumCongr (input.numberedComponentLeftEquiv i) (input.numberedComponentRightEquiv i)

private theorem lifts_vertex (v : Fin (code input i).leftVertices ⊕ Fin (code input i).rightVertices) :
    (S input i).vertexLift (input.numberedComponentSiteEquiv i v) = input.numberedComponentVertexLift i v := by
  cases v with
  | inl v =>
    change Sum.inl ((S input i).leftNumbering ((S input i).leftNumbering.symm
      (input.componentLeftNumbering i v))).val = Sum.inl (input.componentLeftNumbering i v).val
    rw [Equiv.apply_symm_apply]
  | inr v =>
    change Sum.inr ((S input i).rightNumbering ((S input i).rightNumbering.symm
      (input.componentRightNumbering i v))).val = Sum.inr (input.componentRightNumbering i v).val
    rw [Equiv.apply_symm_apply]

private theorem lifts_edge (e : Fin (code input i).edges.length) :
    (S input i).edgeLift (input.numberedComponentEdgeEquiv i e) = input.numberedComponentEdgeLift i e := by
  change ((S input i).edgeEquiv ((S input i).edgeEquiv.symm (input.numberedComponentEdge i e))).val =
    (input.numberedComponentEdge i e).val
  rw [Equiv.apply_symm_apply]

/-- The site equivalence of component `i` sends the source of an edge in `G` to the source in `H`
    of the corresponding edge. -/
theorem numberedComponentReindex_src (e : Fin (code input i).edges.length) :
    input.numberedComponentSiteEquiv i ((G input i).src e) =
      (H input i).src (input.numberedComponentEdgeEquiv i e) := by
  apply (S input i).vertexLift.injective
  rw [lifts_vertex,input.numberedComponentVertexLift_src,(S input i).vertexLift_source,lifts_edge]

/-- The site equivalence of component `i` sends the target of an edge in `G` to the target in `H`
    of the corresponding edge. -/
theorem numberedComponentReindex_dst (e : Fin (code input i).edges.length) :
    input.numberedComponentSiteEquiv i ((G input i).dst e) =
      (H input i).dst (input.numberedComponentEdgeEquiv i e) := by
  apply (S input i).vertexLift.injective
  rw [lifts_vertex,input.numberedComponentVertexLift_dst,(S input i).vertexLift_target,lifts_edge]

private theorem eq_by_endpoints {V E : Type} {G H : MultiGraph V E}
    (src : G.src = H.src) (dst : G.dst = H.dst) : G = H := by
  cases G
  cases H
  cases src
  cases dst
  rfl

/-- The inverse of the reindexing recovers the actual paid graph. -/
theorem numberedComponent_relabel :
    (H input i).relabel (input.numberedComponentSiteEquiv i).symm (input.numberedComponentEdgeEquiv i).symm =
      G input i := by
  apply eq_by_endpoints
  · funext e
    change (input.numberedComponentSiteEquiv i).symm
      ((H input i).src (input.numberedComponentEdgeEquiv i e)) = (G input i).src e
    rw [← input.numberedComponentReindex_src,Equiv.symm_apply_apply]
  · funext e
    change (input.numberedComponentSiteEquiv i).symm
      ((H input i).dst (input.numberedComponentEdgeEquiv i e)) = (G input i).dst e
    rw [← input.numberedComponentReindex_dst,Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.PlaneInput
