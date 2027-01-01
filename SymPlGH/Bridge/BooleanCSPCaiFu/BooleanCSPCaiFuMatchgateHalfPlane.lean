module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateOverlayIdentities
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# Matchgate identities from an ordered plane drawing

The external vertices are ordered along the boundary of the upper
half-plane. The graph drawing separates distinct matching overlay
components, so paired external endpoints cannot interleave.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open PlanarHom.MultiGraph SymPlGH.GHStatement
open scoped Classical unitInterval

noncomputable section

variable {K : Type} {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

def toMultiGraph : PlanarHom.MultiGraph (Fin n ⊕ Fin m) (Fin e) where
  src := graph.source
  dst := graph.target

/-- A graph matchgate drawn in a closed upper half-plane with its
ordered external vertices on the axis. -/
structure OrderedHalfPlaneDrawing where
  drawing : graph.toMultiGraph.PlaneDrawing
  portOnAxis : ∀ p : Fin n, (drawing.point (Sum.inl p)).2 = 0
  portOrder : StrictMono (fun p : Fin n => (drawing.point (Sum.inl p)).1)
  vertexUpper : ∀ vertex, 0 ≤ (drawing.point vertex).2
  curveUpper : ∀ edge (t : I), 0 ≤ (drawing.curve edge t).2

private def matchingOverlaySubgraph (first second : Finset (Fin e))
    (component : (graph.matchingOverlayGraph first second).ConnectedComponent) :
    SelectedSubgraph graph.toMultiGraph where
  vertices := component.supp
  edges := {row | row ∈ first ∪ second ∧ graph.source row ∈ component}
  source_mem := fun _ member => member.2
  target_mem := fun row member =>
    (graph.matchingOverlayComponent_endpoint_mem_iff first second component row member.1).mp member.2

private theorem matchingOverlaySubgraph_reachable (first second : Finset (Fin e))
    (component : (graph.matchingOverlayGraph first second).ConnectedComponent)
    (u v : Fin n ⊕ Fin m) (hu : u ∈ component) (hv : v ∈ component) :
    (graph.matchingOverlaySubgraph first second component).Reachable u v := by
  have lift {a b : component} (walk : component.toSimpleGraph.Walk a b) :
      (graph.matchingOverlaySubgraph first second component).Reachable a.val b.val := by
    induction walk with
    | @nil vertex => exact .refl _ vertex.property
    | @cons a b c adjacent tail ih =>
        have adj : (graph.matchingOverlayGraph first second).Adj a.val b.val := adjacent
        obtain ⟨row, member, ordered | reversed⟩ :=
          (graph.matchingOverlayGraph_adj_iff first second _ _).mp adj
        · have included : row ∈ (graph.matchingOverlaySubgraph first second component).edges :=
            ⟨member, ordered.1 ▸ a.property⟩
          have step := SelectedSubgraph.Reachable.forward row included
          change (graph.matchingOverlaySubgraph first second component).Reachable
            (graph.source row) (graph.target row) at step
          rw [ordered.1, ordered.2] at step
          exact .trans step ih
        · have included : row ∈ (graph.matchingOverlaySubgraph first second component).edges :=
            ⟨member, reversed.1 ▸ b.property⟩
          have step := SelectedSubgraph.Reachable.backward row included
          change (graph.matchingOverlaySubgraph first second component).Reachable
            (graph.target row) (graph.source row) at step
          rw [reversed.1, reversed.2] at step
          exact .trans step ih
  exact lift (component.reachable_toSimpleGraph hu hv).some

private theorem selectedImage_upper (embedding : graph.OrderedHalfPlaneDrawing)
    (selected : SelectedSubgraph graph.toMultiGraph) :
    ∀ point ∈ embedding.drawing.selectedImage selected, 0 ≤ point.2 := by
  intro point member
  rcases (embedding.drawing.mem_selectedImage_iff selected point).mp member with
    ⟨vertex, _, rfl⟩ | ⟨edge, _, t, rfl⟩
  · exact embedding.vertexUpper vertex
  · exact embedding.curveUpper edge t

theorem OrderedHalfPlaneDrawing.matchingOverlaysNoncrossing
    (embedding : graph.OrderedHalfPlaneDrawing) :
    graph.MatchingOverlaysNoncrossing := by
  intro left right first second perfectFirst perfectSecond a p hap hpb
  let mate := graph.matchingOverlayPartner perfectFirst perfectSecond
  let b := mate a
  let q := mate p
  let G := graph.matchingOverlayGraph first second
  let C := G.connectedComponentMk (Sum.inl a.val)
  let D := G.connectedComponentMk (Sum.inl p.val)
  have aMem : Sum.inl a.val ∈ C := (C.mem_supp_iff _).mpr rfl
  have pMem : Sum.inl p.val ∈ D := (D.mem_supp_iff _).mpr rfl
  have reachA : G.Reachable (Sum.inl a.val) (Sum.inl b.val) :=
    graph.matchingOverlayPartner_reachable perfectFirst perfectSecond a
  have reachP : G.Reachable (Sum.inl p.val) (Sum.inl q.val) :=
    graph.matchingOverlayPartner_reachable perfectFirst perfectSecond p
  have bMem : Sum.inl b.val ∈ C := (C.mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.sound reachA.symm)
  have qMem : Sum.inl q.val ∈ D := (D.mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.sound reachP.symm)
  have separate : C ≠ D := by
    intro equal
    have path : G.Reachable (Sum.inl a.val) (Sum.inl p.val) :=
      SimpleGraph.ConnectedComponent.eq.mp equal
    have same := graph.matchingOverlayPartner_eq_of_reachable perfectFirst perfectSecond a p (ne_of_gt hap) path
    exact (ne_of_lt hpb) same.symm
  have disjoint : Disjoint C.supp D.supp := SimpleGraph.pairwise_disjoint_supp_connectedComponent G separate
  have differentPorts (u v : Fin n) (hu : Sum.inl u ∈ C) (hv : Sum.inl v ∈ D) : u ≠ v := by
    intro equal
    subst v
    exact Set.disjoint_left.mp disjoint hu hv
  let S := graph.matchingOverlaySubgraph first second C
  let T := graph.matchingOverlaySubgraph first second D
  have sPath : S.Reachable (Sum.inl a.val) (Sum.inl b.val) :=
    graph.matchingOverlaySubgraph_reachable first second C _ _ aMem bMem
  have tPath : T.Reachable (Sum.inl p.val) (Sum.inl q.val) :=
    graph.matchingOverlaySubgraph_reachable first second D _ _ pMem qMem
  have tReverse : T.Reachable (Sum.inl q.val) (Sum.inl p.val) :=
    graph.matchingOverlaySubgraph_reachable first second D _ _ qMem pMem
  let x (port : Fin n) := (embedding.drawing.point (Sum.inl port)).1
  have coordinate (port : Fin n) : embedding.drawing.point (Sum.inl port) = (x port, 0) :=
    Prod.ext rfl (embedding.portOnAxis port)
  have xOrder : StrictMono x := embedding.portOrder
  constructor
  · by_contra notAfter
    have before : q.val < a.val := lt_of_le_of_ne
      (show q.val ≤ a.val from le_of_not_gt notAfter) (differentPorts _ _ aMem qMem).symm
    exact embedding.drawing.no_interleaved_selected_components T S disjoint.symm
      (graph.selectedImage_upper embedding T) (graph.selectedImage_upper embedding S)
      (xOrder before) (xOrder hap) (xOrder hpb) tReverse sPath
      (coordinate q.val) (coordinate p.val) (coordinate a.val) (coordinate b.val)
  · by_contra notBefore
    have after : b.val < q.val := lt_of_le_of_ne
      (show b.val ≤ q.val from le_of_not_gt notBefore) (differentPorts _ _ bMem qMem)
    exact embedding.drawing.no_interleaved_selected_components S T disjoint
      (graph.selectedImage_upper embedding S) (graph.selectedImage_upper embedding T)
      (xOrder hap) (xOrder hpb) (xOrder after) sPath tPath
      (coordinate a.val) (coordinate b.val) (coordinate p.val) (coordinate q.val)

/-- A graph with the ordered planar drawing has all of the ordered
identities for its retained matching table. -/
theorem OrderedHalfPlaneDrawing.retainedBoundary_hasBinaryMatchgateIdentities [Field K]
    (embedding : graph.OrderedHalfPlaneDrawing) :
    HasBinaryMatchgateIdentities graph.retainedBoundarySignature :=
  graph.retainedBoundarySignature_hasBinaryMatchgateIdentities_of_noncrossing
    (OrderedHalfPlaneDrawing.matchingOverlaysNoncrossing graph embedding)

end

end SymPlGH.Bridge.OrderedOpenWeightedGraph

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

/-- Ordered plane graph matchgates for the Hadamard-transformed symbols
give the checked fixed-language easy side in the source coefficient field. -/
theorem fixedLanguageCaiFuH2MChartClass_of_halfPlaneGraphMatchgates
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {F : Type} [Field F] (map : P.K →+* F)
    (internalCount edgeCount : Fin language.signatureCount → ℕ)
    (scale : Fin language.signatureCount → F)
    (graphs : ∀ label : Fin language.signatureCount,
      OrderedOpenWeightedGraph F (language.arity label) (internalCount label) (edgeCount label))
    (drawings : ∀ label, (graphs label).OrderedHalfPlaneDrawing)
    (realizes : ∀ label : Fin language.signatureCount,
      ∀ word : Fin (language.arity label) → Fin 2,
      map ((Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
        (fixedLanguageSymbolSignature P language label)).table word) =
        scale label * (graphs label).signature word) :
    FixedLanguageCaiFuH2MChartClass P language :=
  fixedLanguageCaiFuH2MChartClass_of_retainedBoundaryIdentities P language map
    internalCount edgeCount scale graphs
    (fun label => OrderedOpenWeightedGraph.OrderedHalfPlaneDrawing.retainedBoundary_hasBinaryMatchgateIdentities
      (graphs label) (drawings label)) realizes

end SymPlGH.Bridge
