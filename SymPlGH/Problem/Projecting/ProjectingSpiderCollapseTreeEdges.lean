module

public import SymPlGH.Problem.Projecting.ProjectingSpiderCollapseFibers
public import PlanarHom.TwoStageRootedOrder

/-!
# Rooted port-path edge lists in the mixed spider assembly

At each left vertex, list the radial edges from the center to its ports,
followed by the retained middle edge at each port. These are the edges to
contract; right-patch triangle sides remain in the quotient.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.ProjectingSpider
open PlanarHom.MultiGraph

variable {L R E : Type} (I : Incidence L R E)
variable {d : PlaneDrawing I.ordinaryHostGraph} {r : ℝ} (T : d.Trimming r)
variable (k : R → ℕ)
  (order : ∀ u : R, Fin (k u) ≃ T.PortAt (.inr u))

/-- The assembled graph of the mixed spider patches. -/
abbrev mixedAssemblyGraph :=
  T.assembledGraph (MixedPatchPrivate k) (MixedPatchEdge T k)
    (mixedPatch T k order)

def leftPortList [Fintype E] (l : L) : List (T.PortAt (.inl l)) :=
  by
    classical
    letI : Finite (T.PortAt (.inl l)) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    letI : Fintype (T.PortAt (.inl l)) := Fintype.ofFinite _
    exact (Finset.univ : Finset (T.PortAt (.inl l))).toList

private theorem mem_leftPortList [Fintype E] (l : L)
    (p : T.PortAt (.inl l)) : p ∈ leftPortList I T l := by
  classical
  simp [leftPortList]

private theorem leftPortEdge_injective (l : L) :
    Function.Injective (fun p : T.PortAt (.inl l) => p.val.1) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext h
  exact (leftPort_false I T l p).trans (leftPort_false I T l q).symm

/-- Center of the contracted tree at one left vertex. -/
def leftTreeRoot (l : L) :
    (E × Bool) ⊕ Σ v : L ⊕ R, MixedPatchPrivate k v :=
  .inr ⟨.inl l,()⟩

/-- The parent-before-child sequence of star edges followed by middle edges. -/
def leftTreeEdges [Fintype E] (l : L) :
    List (E ⊕ Σ v : L ⊕ R, MixedPatchEdge T k v) :=
  (leftPortList I T l).map (fun p => .inr ⟨.inl l,p⟩) ++
  (leftPortList I T l).map (fun p => .inl p.val.1)

/-- Middle edges at a left vertex belong to its tree. -/
theorem leftMiddle_mem_leftTreeEdges [Fintype E] (l : L)
    (e : E) (he : I.left e = l) :
    (Sum.inl e : E ⊕ Σ v : L ⊕ R, MixedPatchEdge T k v) ∈
      leftTreeEdges I T k l := by
  classical
  let p : T.PortAt (.inl l) := ⟨(e,false), by
    simp [PlanarHom.MultiGraph.PlaneDrawing.Trimming.portVertex,
      Incidence.ordinaryHostGraph, he]⟩
  have hp := mem_leftPortList I T l p
  simp only [leftTreeEdges, List.mem_append, List.mem_map]
  right
  exact ⟨p,hp,rfl⟩

/-- A right-patch side is never among the edges selected for contraction. -/
theorem rightPatch_not_mem_leftTreeEdges [Fintype E] (l : L) (u : R)
    (f : LocalStripEdge (k u)) :
    (Sum.inr ⟨.inr u,f⟩ : E ⊕ Σ v : L ⊕ R, MixedPatchEdge T k v) ∉
      leftTreeEdges I T k l := by
  classical
  simp only [leftTreeEdges, List.mem_append, List.mem_map]
  rintro (⟨p,_,h⟩ | ⟨p,_,h⟩)
  · cases h
  · cases h

/-- The vertices of one selected tree are exactly the assembled vertices
owned by its left endpoint. -/
theorem mem_leftTreeVertexSet_iff [Fintype E] (l : L) (v) :
    v ∈ (mixedAssemblyGraph I T k order).rootedEdgeVertexSet
      (leftTreeRoot k l) (leftTreeEdges I T k l) ↔
      collapsedOwner I k v = some l := by
  constructor
  · intro h
    simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_insert_iff] at h
    rcases h with h | ⟨f,hf,h⟩
    · subst v
      rfl
    · simp only [leftTreeEdges, List.mem_append, List.mem_map] at hf
      rcases hf with ⟨p,_,rfl⟩ | ⟨p,_,rfl⟩
      · rcases h with h | h <;> subst v <;>
          simp [mixedAssemblyGraph, collapsedOwner,
            PlanarHom.MultiGraph.PlaneDrawing.Trimming.assembledGraph,
            PlanarHom.MultiGraph.PlaneDrawing.Trimming.embedPatchVertex,
            PlanarHom.MultiGraph.PlaneDrawing.Trimming.radialStarGraph,
            mixedPatch, leftPort_edge I T l p]
      · rcases h with h | h <;> subst v <;>
          simp [mixedAssemblyGraph, collapsedOwner,
            PlanarHom.MultiGraph.PlaneDrawing.Trimming.assembledGraph,
            leftPort_edge I T l p]
  · intro h
    simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_insert_iff]
    cases v with
    | inl x =>
        rcases x with ⟨e,b⟩
        have he : I.left e = l := by simpa [collapsedOwner] using h
        have hf := leftMiddle_mem_leftTreeEdges I T k l e he
        cases b
        · exact Or.inr ⟨.inl e,hf,Or.inl rfl⟩
        · exact Or.inr ⟨.inl e,hf,Or.inr rfl⟩
    | inr x =>
        rcases x with ⟨v,w⟩
        cases v with
        | inl l' =>
            cases w
            have hll : l' = l := by simpa [collapsedOwner] using h
            subst l'
            exact Or.inl rfl
        | inr u => simp [collapsedOwner] at h

/-- The graph-theoretic fibers of the collapsed map are exactly the selected
tree vertex sets, with singleton fibers outside those sets. -/
theorem collapsedVertex_eq_iff_leftTrees [Fintype R] [Fintype E] (v w) :
    collapsedVertex I T k order v = collapsedVertex I T k order w ↔
      v = w ∨ ∃ l : L,
        v ∈ (mixedAssemblyGraph I T k order).rootedEdgeVertexSet
          (leftTreeRoot k l) (leftTreeEdges I T k l) ∧
        w ∈ (mixedAssemblyGraph I T k order).rootedEdgeVertexSet
          (leftTreeRoot k l) (leftTreeEdges I T k l) := by
  simpa only [mem_leftTreeVertexSet_iff] using
    (collapsedVertex_eq_iff I T k order v w)

/-- Each left-shore star followed by its middle edges is a rooted tree order. -/
theorem leftTreeEdges_rootedOrder [Fintype E] (l : L) :
    (mixedAssemblyGraph I T k order).RootedInsertionOrder
      (leftTreeRoot k l) (leftTreeEdges I T k l) := by
  classical
  let G := mixedAssemblyGraph I T k order
  let stars : List (E ⊕ Σ v : L ⊕ R, MixedPatchEdge T k v) :=
    (leftPortList I T l).map (fun p => .inr ⟨.inl l,p⟩)
  let middles : List (E ⊕ Σ v : L ⊕ R, MixedPatchEdge T k v) :=
    (leftPortList I T l).map (fun p => .inl p.val.1)
  change G.RootedInsertionOrder (leftTreeRoot k l) (stars ++ middles)
  apply G.rootedInsertionOrder_twoStage
  · intro s hs m hm
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    intro h
    cases h
  · intro s hs
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
    constructor
    · rfl
    · intro h; cases h
  · intro m hm
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
    intro h; cases h
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    refine ⟨.inr ⟨.inl l,p⟩,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    simp [G,
      PlanarHom.MultiGraph.PlaneDrawing.Trimming.assembledGraph,
      PlanarHom.MultiGraph.PlaneDrawing.Trimming.embedPatchVertex,
      PlanarHom.MultiGraph.PlaneDrawing.Trimming.radialStarGraph,
      mixedPatch]
    exact Prod.ext rfl (leftPort_false I T l p)
  · intro m hm f hf
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
    rcases List.mem_append.mp hf with hs | hm'
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hs
      intro h; cases h
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm'
      intro h
      have hb : true = false := congrArg Prod.snd (Sum.inl_injective h)
      cases hb
  · have hports : (leftPortList I T l).Nodup := by
      letI : Finite (T.PortAt (.inl l)) :=
        Finite.of_injective Subtype.val Subtype.val_injective
      letI : Fintype (T.PortAt (.inl l)) := Fintype.ofFinite _
      simpa [leftPortList] using
        (Finset.nodup_toList (Finset.univ : Finset (T.PortAt (.inl l))))
    have hstarInj : Function.Injective
        (fun p : T.PortAt (.inl l) =>
          G.dst (Sum.inr ⟨.inl l,p⟩)) := by
      intro p q h
      apply Subtype.ext
      exact Sum.inl_injective h
    have hmidInj : Function.Injective
        (fun p : T.PortAt (.inl l) => G.dst (Sum.inl p.val.1)) := by
      intro p q h
      change (Sum.inl (p.val.1,true) :
        (E × Bool) ⊕ Σ v : L ⊕ R, MixedPatchPrivate k v) =
        Sum.inl (q.val.1,true) at h
      have hpair : (p.val.1,true) = (q.val.1,true) := Sum.inl_injective h
      have he0 := congrArg (fun x : E × Bool => x.1) hpair
      have he : p.val.1 = q.val.1 := he0
      exact leftPortEdge_injective I T l he
    rw [List.map_append, List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · change (List.map G.dst
        (List.map (fun p : T.PortAt (.inl l) => Sum.inr ⟨.inl l,p⟩)
          (leftPortList I T l))).Nodup
      rw [List.map_map]
      exact hports.map hstarInj
    · change (List.map G.dst
        (List.map (fun p : T.PortAt (.inl l) => Sum.inl p.val.1)
          (leftPortList I T l))).Nodup
      rw [List.map_map]
      exact hports.map hmidInj
    · intro a ha b hb
      change a ∈ List.map G.dst
        (List.map (fun p : T.PortAt (.inl l) => Sum.inr ⟨.inl l,p⟩)
          (leftPortList I T l)) at ha
      change b ∈ List.map G.dst
        (List.map (fun p : T.PortAt (.inl l) => Sum.inl p.val.1)
          (leftPortList I T l)) at hb
      rw [List.map_map] at ha hb
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
      intro h
      have hpair : p.val = (q.val.1,true) := Sum.inl_injective h
      have hbool : p.val.2 = true := congrArg Prod.snd hpair
      exact Bool.false_ne_true ((leftPort_false I T l p).symm.trans hbool)

end SymPlGH.ProjectingSpider
