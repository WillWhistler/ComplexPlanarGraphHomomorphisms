module

public import Schoenflies.Graph.Tree
public import Schoenflies.FaceCycles
public import Schoenflies.SimpleArc

/-!
# Spanning tree of the exterior polygonal overlay

Cut the polygonal union at all prescribed attachment points before
choosing tree edges. All prescribed points remain literal vertices.
-/

@[expose] public section

noncomputable section

open Set
open scoped Graph

namespace Graph

variable {A B : Type*}

/-- Delete a cycle edge while preserving connectivity and all
vertices, until the finite connected graph is a spanning tree. -/
theorem _root_.SymPlGH.Problem.exists_finite_spanningTree_of_connected {G : Graph A B} [G.Finite] (connected : G.Connected) :
    ∃ T : Graph A B, T ≤ G ∧ T.vertexSet = G.vertexSet ∧ T.IsTree := by
  suffices descend : ∀ n (H : Graph A B), H.edgeSet.ncard = n → H.Finite → H.Connected →
      ∃ T : Graph A B, T ≤ H ∧ T.vertexSet = H.vertexSet ∧ T.IsTree from
    descend G.edgeSet.ncard G rfl inferInstance connected
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H count finiteH connectedH
    by_cases acyclic : H.IsAcyclic
    · exact ⟨H,le_refl H,rfl,connectedH,acyclic⟩
    · obtain ⟨e,on_cycle⟩ := Classical.not_forall_not.mp (mt isAcyclic_iff.mpr acyclic)
      let cut := H.deleteEdges {e}
      have smaller : cut.edgeSet.ncard < n := by
        rw [← count]
        apply Set.ncard_lt_ncard _ (Graph.finite_edgeSet (G := H))
        exact (Set.ssubset_iff_of_subset (show cut.edgeSet ⊆ H.edgeSet from Set.sdiff_subset)).mpr
          ⟨e,on_cycle.edge_mem,by simp [cut]⟩
      have beneath : cut ≤ H := deleteEdges_le
      obtain ⟨T,sub,vertices,tree⟩ :=
        ih _ smaller cut rfl (Finite.of_le beneath) (connectedH.deleteEdges_singleton on_cycle)
      exact ⟨T,sub.trans beneath,vertices.trans (vertexSet_deleteEdges H _),tree⟩

end Graph

namespace Schoenflies

/-- Build a literal drawn tree wholly in a connected polygonal
cover, retaining each supplied cut point as a vertex. -/
theorem exists_segmentSpanningTree {pieces : List Piece}
    (nondeg : ∀ p ∈ pieces, p.Nondeg) (connected : IsPreconnected (cover pieces))
    (present : (cover pieces).Nonempty) (marked : List Plane)
    (markedOn : ∀ p ∈ marked, p ∈ cover pieces) :
    ∃ T : Graph Plane Piece, T.Finite ∧ T.IsTree ∧ T.IsDrawing segmentDrawing ∧
      T.pointSet segmentDrawing ⊆ cover pieces ∧ ∀ p ∈ marked, p ∈ T.vertexSet := by
  obtain ⟨cuts,ends,meets⟩ := exists_cut_points pieces
  let points := marked ++ cuts
  have allEnds : EndsAreCut pieces points := fun p on x endpoint =>
    List.mem_append_right _ (ends p on x endpoint)
  have allMeets : MeetsAreCut pieces points := by
    intro p hp q hq ne notCollinear
    obtain ⟨x,y,read,cutX,cutY⟩ := meets p hp q hq ne notCollinear
    exact ⟨x,y,read,List.mem_append_right _ cutX,List.mem_append_right _ cutY⟩
  let O := overlayGraph pieces points
  have vertexCut (x : Plane) (on : x ∈ O.vertexSet) : x ∈ points := by
    obtain ⟨p,inEdges,endpt⟩ := overlayGraph_mem_vertexSet.mp on
    exact overlayPieces_ends_cut allEnds p inEdges x endpt
  have covered : O.pointSet segmentDrawing = cover pieces :=
    overlayGraph_pointSet pieces points
  have vertexIn (x : Plane) (on : x ∈ O.vertexSet) : x ∈ cover pieces :=
    covered ▸ Graph.vertexSet_subset_pointSet (drawing := segmentDrawing) on
  have nonemptyVertices : O.vertexSet.Nonempty := by
    obtain ⟨x,on⟩ := present
    rw [← covered] at on
    rcases on with vertex | onEdge
    · exact ⟨x,vertex⟩
    · obtain ⟨e,edge,_⟩ := Set.mem_iUnion₂.mp onEdge
      obtain ⟨u,v,link⟩ := O.exists_isLink_of_mem_edgeSet edge
      exact ⟨u,link.left_mem⟩
  have connectivity : O.Connected := ⟨nonemptyVertices,fun a ha b hb =>
    overlayGraph_reaches nondeg connected allEnds allMeets (vertexCut a ha) (vertexCut b hb)
      (vertexIn a ha) (vertexIn b hb)⟩
  let _ : O.Finite := overlayGraph_finite pieces points
  obtain ⟨T,sub,equalVertices,tree⟩ := (SymPlGH.Problem.exists_finite_spanningTree_of_connected (connected := connectivity))
  refine ⟨T,Graph.Finite.of_le sub,tree,(overlayGraph_isDrawing pieces points nondeg allEnds allMeets).mono sub,?_,?_⟩
  · intro x on
    rw [← covered]
    rcases on with vertex | edge
    · exact Graph.vertexSet_subset_pointSet (show x ∈ O.vertexSet from equalVertices ▸ vertex)
    · obtain ⟨e,he,onEdge⟩ := Set.mem_iUnion₂.mp edge
      exact Graph.edgeArc_subset_pointSet (sub.edgeSet_mono he) onEdge
  · intro p on
    rw [equalVertices]
    exact overlayGraph_mem_vertexSet_of_mem_cover nondeg (List.mem_append_left _ on) (markedOn p on)

end Schoenflies
