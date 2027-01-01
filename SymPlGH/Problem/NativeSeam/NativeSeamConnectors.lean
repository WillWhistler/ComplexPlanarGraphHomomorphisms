module

public import SymPlGH.Problem.NativeSeam.NativeSeamGlue
public import PlanarHom.PlanarEdgeContractionExistence
public import PlanarHom.PlanarSeparatedTreeQuotient
public import PlanarHom.IncidenceEmbedding

/-!
# Contract the geometric connectors of a native sewing

Each wire connects exactly two distinct exposed sockets. The
connectors are pairwise vertex-disjoint. Contracting just these
auxiliary edges retains the original gadget incidences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
variable (A : NativeSeamGraph P Port Wire)
variable (ends : ((c : C) × Port c) ≃ Wire × Bool)

/-- The vertices before contracting the connectors. -/
abbrev DetachedVertex := (Wire × Bool) ⊕ ((c : C) × A.Private c)

/-- The detached vertex of a local vertex. -/
def detachedVertex (c : C) (v : A.Local c) : A.DetachedVertex :=
  (Sum.map (fun p => ends ⟨c,p⟩) (fun p => ⟨c,p⟩)) ((SymPlGH.orderedPortVertexEquiv (A.ports c)).symm v)

/-- A port vertex of a coupon becomes the detached end of its wire. -/
@[simp] theorem detachedVertex_port (c : C) (p : Port c) :
    A.detachedVertex ends c (A.ports c p) = .inl (ends ⟨c,p⟩) := by
  unfold detachedVertex
  rw [← SymPlGH.orderedPortVertexEquiv_port,Equiv.symm_apply_apply]
  rfl

/-- A private vertex of a coupon stays a private detached vertex. -/
@[simp] theorem detachedVertex_private (c : C) (p : A.Private c) :
    A.detachedVertex ends c p.val = .inr ⟨c,p⟩ := by
  unfold detachedVertex
  rw [← SymPlGH.orderedPortVertexEquiv_private,Equiv.symm_apply_apply]
  rfl

/-- Identify the two ends of each wire. -/
def identify : A.DetachedVertex → A.Vertex :=
  Sum.map Prod.fst id

/-- The identification of detached vertices is surjective. -/
theorem identify_surjective : Function.Surjective A.identify := by
  rintro (w | p)
  · exact ⟨.inl (w,false),rfl⟩
  · exact ⟨.inr p,rfl⟩

variable (wire_at : ∀ c p, (ends ⟨c,p⟩).1 = A.seam c p)

include wire_at in
/-- A detached vertex is identified with its vertex. -/
theorem identify_detachedVertex (c : C) (v : A.Local c) :
    A.identify (A.detachedVertex ends c v) = A.vertex c v := by
  obtain ⟨port|privateV,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective v
  · rw [SymPlGH.orderedPortVertexEquiv_port,A.detachedVertex_port,A.vertex_port]
    exact congrArg Sum.inl (wire_at c port)
  · rw [SymPlGH.orderedPortVertexEquiv_private,A.detachedVertex_private,A.vertex_private]
    rfl

/-- Add one geometric connector per rail. Each old edge keeps the
two detached addresses of its owning piece. -/
def detachedGraph : MultiGraph A.DetachedVertex (A.Edge ⊕ Wire) where
  src := Sum.elim
    (fun e => A.detachedVertex ends e.1 ((A.localGraph e.1).src e.2)) (fun w => .inl (w,false))
  dst := Sum.elim
    (fun e => A.detachedVertex ends e.1 ((A.localGraph e.1).dst e.2)) (fun w => .inl (w,true))

include wire_at in
/-- Contracting the connectors of the detached graph gives the sewn graph. -/
theorem detachedGraph_quotient :
    (A.detachedGraph ends).quotientGraph A.identify (Sum.inl : A.Edge → A.Edge ⊕ Wire) = A.graph := by
  exact congrArg₂ (fun src dst => (⟨src,dst⟩ : MultiGraph A.Vertex A.Edge))
    (funext fun e => A.identify_detachedVertex ends wire_at e.1 _)
    (funext fun e => A.identify_detachedVertex ends wire_at e.1 _)

private theorem connector_ends (w : Wire) (v : A.DetachedVertex) :
    v ∈ (A.detachedGraph ends).rootedEdgeVertexSet (.inl (w,false)) [.inr w] ↔
      ∃ bit : Bool, v = .inl (w,bit) := by
  simp only [MultiGraph.rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    List.mem_singleton]
  constructor
  · rintro (root | ⟨e,rfl,atEdge⟩)
    · exact ⟨false,root⟩
    · rcases atEdge with atLeft | atRight
      · exact ⟨false,atLeft⟩
      · exact ⟨true,atRight⟩
  · rintro ⟨b,read⟩
    cases b
    · exact Or.inl read
    · exact Or.inr ⟨.inr w,rfl,Or.inr read⟩

private theorem connector_separated (w z : Wire) (distinct : w ≠ z) :
    Disjoint ((A.detachedGraph ends).rootedEdgeVertexSet (.inl (w,false)) [.inr w])
      ((A.detachedGraph ends).rootedEdgeVertexSet (.inl (z,false)) [.inr z]) := by
  apply Set.disjoint_left.mpr
  intro v first second
  obtain ⟨b,read⟩ := (A.connector_ends ends w v).mp first
  obtain ⟨c,other⟩ := (A.connector_ends ends z v).mp second
  exact distinct (congrArg Prod.fst (Sum.inl.inj (read.symm.trans other)))

private theorem identify_fibres (v u : A.DetachedVertex) :
    A.identify v = A.identify u ↔ v = u ∨ ∃ w : Wire,
      v ∈ (A.detachedGraph ends).rootedEdgeVertexSet (.inl (w,false)) [.inr w] ∧
      u ∈ (A.detachedGraph ends).rootedEdgeVertexSet (.inl (w,false)) [.inr w] := by
  simp only [A.connector_ends ends]
  constructor
  · cases v with
    | inl v =>
      cases u with
      | inl u =>
        intro read
        exact Or.inr ⟨v.1,⟨v.2,rfl⟩,⟨u.2,congrArg (fun w => Sum.inl (w,u.2))
          ((Sum.inl.inj read : v.1 = u.1).symm)⟩⟩
      | inr _ => intro read; cases read
    | inr v =>
      cases u with
      | inl _ => intro read; cases read
      | inr _ =>
        intro read
        exact Or.inl (congrArg Sum.inr (Sum.inr.inj read))
  · rintro (rfl | ⟨w,⟨b,rfl⟩,⟨c,rfl⟩⟩) <;> rfl

variable [Fintype C] [Fintype Wire]

include wire_at in
/-- The exact physical graph is plane once its detached pieces
are drawn with one auxiliary curve for each actual connector. -/
theorem planar_of_detached (plane : (A.detachedGraph ends).Planar) : A.graph.Planar := by
  obtain ⟨D⟩ := plane.exists_polygonalDrawing
  let graph := A.detachedGraph ends
  have fibre (u v : A.DetachedVertex) :
      A.identify u = A.identify v ↔ u = v ∨ ∃ w : Wire,
        D.drawing.point u ∈ D.drawing.drawnTreeSupport (.inl (w,false)) [.inr w] ∧
        D.drawing.point v ∈ D.drawing.drawnTreeSupport (.inl (w,false)) [.inr w] := by
    simpa only [D.drawing.point_mem_drawnTreeSupport_iff] using A.identify_fibres ends u v
  have out := D.planar_quotient_of_separated_trees
    (fun w : Wire => (.inl (w,false) : A.DetachedVertex)) (fun w : Wire => [Sum.inr w])
    (fun w => graph.rootedInsertionOrder_singleton (.inr w) (by
      intro same
      cases congrArg Prod.snd (Sum.inl.inj same)))
    (A.connector_separated ends) A.identify A.identify_surjective Sum.inl Sum.inl_injective fibre
    (fun e w different => (Sum.inl_ne_inr (a := e) (b := w)) (List.mem_singleton.mp different))
  exact (A.detachedGraph_quotient ends wire_at) ▸ out

end SymPlGH.TwoSorted.NativeSeamGraph
