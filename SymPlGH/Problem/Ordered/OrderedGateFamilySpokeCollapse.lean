module

public import SymPlGH.Problem.Ordered.OrderedGateFamilySpokes
public import PlanarHom.PlanarSeparatedTreeQuotient
public import PlanarHom.TwoStageRootedOrder

/-!
# Planarity after identifying the ordered gate ports

The variable stars and the gate spokes are disjoint rooted trees.
Contracting these trees identifies the gate boundaries with their
original variables while keeping every private vertex and edge of
an inserted gate and every original binary arc.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGateFamily

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {V E R : Type} {n : R → ℕ} {W F : R → Type}
variable {src dst : E → V} {ports : (g : R) → Fin (n g) → V}
variable {D : PlaneDrawing (incidenceGraph src dst ports)} {radius : ℝ}
variable (cut : D.Trimming radius)

/-- Ordered substitution identifies each port with its specified original
variable. Two occurrences of one variable remain distinct incidences. -/
def attachedGraph (src dst : E → V) (ports : (g : R) → Fin (n g) → V)
    (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g)) :
    MultiGraph (V ⊕ Σ g, W g) (E ⊕ Σ g, F g) where
  src
    | .inl e => .inl (src e)
    | .inr ⟨g,e⟩ => Sum.elim (Sum.inl ∘ ports g) (fun w => .inr ⟨g,w⟩) ((inner g).src e)
  dst
    | .inl e => .inl (dst e)
    | .inr ⟨g,e⟩ => Sum.elim (Sum.inl ∘ ports g) (fun w => .inr ⟨g,w⟩) ((inner g).dst e)

private def collapse : ExpandedVertex V E R n W → V ⊕ Σ g, W g
  | .inl p => .inl (halfEdgeVariable src dst ports p)
  | .inr ⟨.inl v,()⟩ => .inl v
  | .inr ⟨.inr g,w⟩ => .inr ⟨g,w⟩

private def root (v : V) : ExpandedVertex V E R n W := .inr ⟨.inl v,()⟩

private def radial (v : V) (p : cut.PortAt (.inl v)) : ExpandedEdge cut F := .inr ⟨.inl v,p⟩

private def spoke (s : Slot R n) : ExpandedEdge cut F := .inl (.inr s)

private def keep : (E ⊕ Σ g, F g) → ExpandedEdge cut F
  | .inl e => .inl (.inl e)
  | .inr ⟨g,e⟩ => .inr ⟨.inr g,e⟩

private theorem keep_injective : Function.Injective (keep (F := F) cut) := by
  rintro (e | ⟨g,i⟩) (f | ⟨h,j⟩) eq
  · cases eq
    rfl
  · cases eq
  · cases eq
  · cases eq
    rfl

private theorem quotient_eq_attachedGraph (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g)) :
    (expandedGraph cut inner).quotientGraph (collapse (src := src) (dst := dst) (ports := ports))
      (keep cut) = attachedGraph src dst ports inner := by
  apply congrArg₂ MultiGraph.mk
  · funext e
    rcases e with e | ⟨g,i⟩
    · rfl
    · change collapse (src := src) (dst := dst) (ports := ports)
        (cut.embedPatchVertex (Private W) (.inr g) ((insideNumber cut g) ((inner g).src i))) =
          Sum.elim (Sum.inl ∘ ports g) (fun w => .inr ⟨g,w⟩) ((inner g).src i)
      generalize (inner g).src i = x
      cases x <;> rfl
  · funext e
    rcases e with e | ⟨g,i⟩
    · rfl
    · change collapse (src := src) (dst := dst) (ports := ports)
        (cut.embedPatchVertex (Private W) (.inr g) ((insideNumber cut g) ((inner g).dst i))) =
          Sum.elim (Sum.inl ∘ ports g) (fun w => .inr ⟨g,w⟩) ((inner g).dst i)
      generalize (inner g).dst i = x
      cases x <;> rfl

variable [Fintype E] [Fintype R]

private def radials (v : V) : List (ExpandedEdge cut F) :=
  letI : Fintype (cut.PortAt (.inl v)) := Fintype.ofInjective Subtype.val Subtype.val_injective
  (Finset.univ : Finset (cut.PortAt (.inl v))).toList.map (radial cut v)

private def spokes (v : V) : List (ExpandedEdge cut F) :=
  (Finset.univ.filter (fun s : Slot R n => ports s.1 s.2 = v)).toList.map (spoke cut)

private def tree (v : V) : List (ExpandedEdge cut F) := radials cut v ++ spokes cut v

private theorem mem_radials (v : V) (e : ExpandedEdge cut F) :
    e ∈ radials cut v ↔ ∃ p, radial cut v p = e := by
  simp [radials]

omit [Fintype E] in
private theorem mem_spokes (v : V) (e : ExpandedEdge cut F) :
    e ∈ spokes cut v ↔ ∃ s, ports s.1 s.2 = v ∧ spoke cut s = e := by
  simp [spokes]

private theorem tree_rooted (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g)) (v : V) :
    (expandedGraph cut inner).RootedInsertionOrder (root v) (tree cut v) := by
  apply (expandedGraph cut inner).rootedInsertionOrder_twoStage
  · intro e he f hf
    obtain ⟨p,rfl⟩ := (mem_radials cut v e).mp he
    obtain ⟨s,_,rfl⟩ := (mem_spokes cut v f).mp hf
    exact Sum.inr_ne_inl
  · intro e he
    obtain ⟨p,rfl⟩ := (mem_radials cut v e).mp he
    exact ⟨rfl,Sum.inl_ne_inr⟩
  · intro e he
    obtain ⟨s,_,rfl⟩ := (mem_spokes cut v e).mp he
    exact Sum.inl_ne_inr
  · intro e he
    obtain ⟨s,hv,rfl⟩ := (mem_spokes cut v e).mp he
    let p : cut.PortAt (.inl v) := ⟨(.inr s,false),congrArg Sum.inl hv⟩
    exact ⟨radial cut v p,(mem_radials cut v _).mpr ⟨p,rfl⟩,rfl⟩
  · intro e he f hf
    obtain ⟨s,_,rfl⟩ := (mem_spokes cut v e).mp he
    rcases List.mem_append.mp hf with hr | hs
    · obtain ⟨p,rfl⟩ := (mem_radials cut v f).mp hr
      exact Sum.inl_ne_inr
    · obtain ⟨t,_,rfl⟩ := (mem_spokes cut v f).mp hs
      intro same
      cases congrArg Prod.snd (Sum.inl_injective same)
  · rw [List.map_append]
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · unfold radials
      rw [List.map_map]
      exact (Finset.nodup_toList _).map (fun _ _ h => Subtype.ext (Sum.inl_injective h))
    · unfold spokes
      rw [List.map_map]
      exact (Finset.nodup_toList _).map (fun _ _ h =>
        Sum.inr_injective (congrArg Prod.fst (Sum.inl_injective h)))
    · intro x hx y hy same
      subst y
      obtain ⟨e,he,read⟩ := List.mem_map.mp hx
      obtain ⟨f,hf,read'⟩ := List.mem_map.mp hy
      obtain ⟨p,rfl⟩ := (mem_radials cut v e).mp he
      obtain ⟨s,_,rfl⟩ := (mem_spokes cut v f).mp hf
      have eq : p.val = (.inr s,true) := Sum.inl_injective (read.trans read'.symm)
      have h := p.property
      rw [eq] at h
      cases h

private theorem tree_vertex (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g)) (v : V)
    (x : ExpandedVertex V E R n W) :
    x ∈ (expandedGraph cut inner).rootedEdgeVertexSet (root v) (tree cut v) ↔
      collapse (src := src) (dst := dst) (ports := ports) x = .inl v := by
  simp only [rootedEdgeVertexSet,Set.mem_union,Set.mem_singleton_iff,Set.mem_iUnion,
    Set.mem_insert_iff,tree,List.mem_append]
  constructor
  · rintro (rfl | ⟨e,he,hx⟩)
    · rfl
    rcases he with hr | hs
    · obtain ⟨p,rfl⟩ := (mem_radials cut v e).mp hr
      rcases hx with rfl | rfl
      · rfl
      · exact congrArg Sum.inl (halfEdgeVariable_at_variable cut v p)
    · obtain ⟨s,hv,rfl⟩ := (mem_spokes cut v e).mp hs
      rcases hx with rfl | rfl <;> exact congrArg Sum.inl hv
  · intro hv
    rcases x with ⟨e | ⟨g,i⟩,pos⟩ | ⟨w | g,z⟩
    · let p : cut.PortAt (.inl v) := ⟨(.inl e,pos),by
        cases pos
        · change Sum.inl (src e) = Sum.inl v
          simpa [collapse,halfEdgeVariable] using hv
        · change Sum.inl (dst e) = Sum.inl v
          simpa [collapse,halfEdgeVariable] using hv⟩
      exact Or.inr ⟨radial cut v p,Or.inl ((mem_radials cut v _).mpr ⟨p,rfl⟩),Or.inr rfl⟩
    · exact Or.inr ⟨spoke cut ⟨g,i⟩,Or.inr ((mem_spokes cut v _).mpr
        ⟨⟨g,i⟩,Sum.inl_injective hv,rfl⟩),by cases pos; exact Or.inl rfl; exact Or.inr rfl⟩
    · cases z
      exact Or.inl (congrArg root (Sum.inl_injective hv))
    · cases hv

omit [Fintype E] [Fintype R] in
private theorem collapse_eq_of_private (x : ExpandedVertex V E R n W) (g : R) (w : W g)
    (h : collapse (src := src) (dst := dst) (ports := ports) x = .inr ⟨g,w⟩) :
    x = .inr ⟨.inr g,w⟩ := by
  rcases x with p | ⟨v | j,z⟩
  · cases h
  · cases z
    cases h
  · have same : (⟨j,z⟩ : Σ g, W g) = ⟨g,w⟩ := Sum.inr_injective h
    cases same
    rfl

/-- A plane drawing with its ordered disks substituted before contraction
certifies a plane drawing of the literal graph attached at the old vertices. -/
theorem attachedGraph_planar_of_expansion [Fintype V] [∀ g, Fintype (W g)] [∀ g, Fintype (F g)]
    (inner : ∀ g, MultiGraph (Fin (n g) ⊕ W g) (F g)) (plane : (expandedGraph cut inner).Planar) :
    (attachedGraph src dst ports inner).Planar := by
  obtain ⟨D⟩ := plane.exists_polygonalDrawing
  rw [← quotient_eq_attachedGraph cut inner]
  apply D.planar_quotient_of_separated_trees root (tree cut) (tree_rooted cut inner)
  · intro v w distinct
    apply Set.disjoint_left.mpr
    intro x hv hw
    exact distinct (Sum.inl_injective (((tree_vertex cut inner v x).mp hv).symm.trans
      ((tree_vertex cut inner w x).mp hw)))
  · rintro (v | ⟨g,w⟩)
    · exact ⟨root v,rfl⟩
    · exact ⟨.inr ⟨.inr g,w⟩,rfl⟩
  · exact keep_injective cut
  · intro x y
    simp only [D.drawing.point_mem_drawnTreeSupport_iff,tree_vertex]
    constructor
    · intro eq
      cases value : collapse (src := src) (dst := dst) (ports := ports) y with
      | inl v => exact Or.inr ⟨v,eq.trans value,rfl⟩
      | inr gw =>
        exact Or.inl ((collapse_eq_of_private _ gw.1 gw.2 (eq.trans value)).trans
          (collapse_eq_of_private _ gw.1 gw.2 value).symm)
    · rintro (rfl | ⟨_,hx,hy⟩)
      · rfl
      · exact hx.trans hy.symm
  · intro f v h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p,eq⟩ := (mem_radials cut v _).mp h
      rcases f with f | ⟨g,i⟩ <;> cases eq
    · obtain ⟨s,_,eq⟩ := (mem_spokes cut v _).mp h
      rcases f with f | ⟨g,i⟩ <;> cases eq

end SymPlGH.OrderedGateFamily
