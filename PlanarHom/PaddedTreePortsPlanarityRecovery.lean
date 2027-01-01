module

public import PlanarHom.PaddedTreePortsHostFibers
public import PlanarHom.PlanarSeparatedTreeQuotient

/-!
# Removing padded port paths from a plane drawing

The sorted host trees are pairwise separated and have exactly the owner-map
fibers. Simultaneously contracting them in a plane drawing leaves the
original tree edges and the inside edges, attached at their original hosts.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.MultiGraph

variable {B V Ei Et : Type*} (M : MultiGraph B Ei) (T : MultiGraph V Et)
  (host : B → V) (depth : V → ℕ) (boundary : ℕ)

/-- A planar drawing of the padded graph yields planarity of the graph
before its auxiliary port paths were inserted. -/
theorem attachInsideToTree_planar_of_padded
    [Finite B] [Finite V] [Finite Ei] [Finite Et]
    (hinside : ∀ v, depth v < boundary)
    (hTdst : Function.Injective T.dst)
    (hG : (glueAtBoundary M
      (paddedTreePorts T host depth boundary)).Planar) :
    (attachInsideToTree M T host).Planar := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype Ei := Fintype.ofFinite Ei
  letI : Fintype Et := Fintype.ofFinite Et
  letI : DecidableEq V := Classical.decEq V
  letI : Finite (paddedLegNode host depth boundary) :=
    paddedLegNode_finite host depth boundary
  letI : Finite (paddedLegEdge host depth boundary) :=
    paddedLegEdge_finite host depth boundary
  letI : Fintype (paddedLegNode host depth boundary) := Fintype.ofFinite _
  letI : Fintype (paddedLegEdge host depth boundary) := Fintype.ofFinite _
  letI : Finite (B ⊕ (V ⊕ paddedLegNode host depth boundary)) :=
    inferInstance
  obtain ⟨D⟩ := hG.exists_polygonalDrawing
  have hpoint (x y : B ⊕ (V ⊕ paddedLegNode host depth boundary)) :
      paddedTreeOwner host depth boundary x =
        paddedTreeOwner host depth boundary y ↔
        x = y ∨ ∃ v : V,
          D.drawing.point x ∈ D.drawing.drawnTreeSupport
            (.inr (.inl v))
            (paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v) ∧
          D.drawing.point y ∈ D.drawing.drawnTreeSupport
            (.inr (.inl v))
            (paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v) := by
    simpa only [D.drawing.point_mem_drawnTreeSupport_iff] using
      (paddedTreeOwner_eq_iff_hostTrees M T host depth boundary hinside x y)
  have hret (f : Ei ⊕ Et) (v : V) :
      paddedTreeRetainedEdge (host := host) (depth := depth)
        (boundary := boundary) f ∉
          paddedHostTreeEdges (Ei := Ei) (E := Et) host depth boundary v := by
    intro h
    obtain ⟨pk, hpk, _⟩ :=
      (mem_paddedHostTreeEdges host depth boundary v _).mp h
    cases f <;> cases hpk
  have hplan := D.planar_quotient_of_separated_trees
    (fun v : V => (.inr (.inl v) :
      B ⊕ (V ⊕ paddedLegNode host depth boundary)))
    (fun v => paddedHostTreeEdges (Ei := Ei) (E := Et)
      host depth boundary v)
    (fun v => paddedHostTreeEdges_rootedOrder host depth boundary
      M T hTdst v)
    (fun v w hvw => paddedHostTreeVertexSets_disjoint
      M T host depth boundary hinside hvw)
    (paddedTreeOwner host depth boundary)
    (paddedTreeOwner_surjective host depth boundary)
    (paddedTreeRetainedEdge (Ei := Ei) (Et := Et)
      host depth boundary)
    (paddedTreeRetainedEdge_injective (Ei := Ei) (Et := Et)
      host depth boundary)
    hpoint hret
  simpa only [paddedTreePorts_quotientGraph_eq] using hplan

end PlanarHom.MultiGraph
