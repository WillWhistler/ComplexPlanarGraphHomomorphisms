module

public import SymPlGH.Problem.Mixed.MixedTrianglePatch
public import PlanarHom.PlanarSeparatedTreeQuotient
public import PlanarHom.TwoStageRootedOrder

/-!
# Planarity after collapsing the variable incidences

For each original variable, the radial star and its incident
triangle spokes form a two-level tree. These trees are disjoint.
Their quotient keeps all binary occurrences and all three sides
of each triangle, with the original variables as vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom.MultiGraph

variable {V E R : Type} (src dst : E → V) (ports : R → Fin 3 → V)

def MixedTrianglePlanarExpansion.portVariable : IncidenceEdge E R × Bool → V
  | (.inl e,b) => if b then dst e else src e
  | (.inr (u,i),_) => ports u i
open MixedTrianglePlanarExpansion

def MixedTrianglePlanarExpansion.collapse : PatchedVertex E R V → V
  | .inl p => portVariable src dst ports p
  | .inr ⟨.inl v,_⟩ => v
  | .inr ⟨.inr _,impossible⟩ => impossible.elim

variable {src dst ports} {d : PlaneDrawing (incidenceGraph src dst ports)} {radius : ℝ}
variable (cut : d.Trimming radius)

private theorem portVariable_of_left {v : V} (p : cut.PortAt (.inl v)) :
    portVariable src dst ports p.val = v := by
  rcases p with ⟨⟨e | ⟨u,i⟩,b⟩,hv⟩ <;> cases b
  · exact Sum.inl_injective hv
  · exact Sum.inl_injective hv
  · exact Sum.inl_injective hv
  · cases hv

def MixedTrianglePlanarExpansion.root (v : V) : PatchedVertex E R V := .inr ⟨.inl v,()⟩

def MixedTrianglePlanarExpansion.radial (v : V) (p : cut.PortAt (.inl v)) : PatchedEdge cut :=
  .inr ⟨.inl v,p⟩

def MixedTrianglePlanarExpansion.spoke (s : R × Fin 3) : PatchedEdge cut := .inl (.inr s)

private theorem radial_src (v : V) (p : cut.PortAt (.inl v)) :
    (patchedGraph cut).src (radial cut v p) = root v := rfl

section Forest

variable [Fintype E] [Fintype R]

def radialEdges (v : V) : List (PatchedEdge cut) :=
  letI : Fintype (cut.PortAt (.inl v)) :=
    Fintype.ofInjective Subtype.val Subtype.val_injective
  (Finset.univ : Finset (cut.PortAt (.inl v))).toList.map (radial cut v)

def spokeEdges (v : V) : List (PatchedEdge cut) := by
  classical
  exact (Finset.univ.filter (fun s : R × Fin 3 => ports s.1 s.2 = v)).toList.map (spoke cut)

def MixedTrianglePlanarExpansion.tree (v : V) : List (PatchedEdge cut) := radialEdges cut v ++ spokeEdges cut v

private theorem mem_radialEdges (v : V) (e : PatchedEdge cut) :
    e ∈ radialEdges cut v ↔ ∃ p, radial cut v p = e := by
  simp [radialEdges]

omit [Fintype E] in
private theorem mem_spokeEdges (v : V) (e : PatchedEdge cut) :
    e ∈ spokeEdges cut v ↔ ∃ s, ports s.1 s.2 = v ∧ spoke cut s = e := by
  simp [spokeEdges]

private theorem tree_rooted (v : V) :
    (patchedGraph cut).RootedInsertionOrder (root v) (tree cut v) := by
  let G := patchedGraph cut
  apply G.rootedInsertionOrder_twoStage
  · intro e he f hf
    obtain ⟨p,rfl⟩ := (mem_radialEdges cut v e).mp he
    obtain ⟨s,_,rfl⟩ := (mem_spokeEdges cut v f).mp hf
    exact Sum.inr_ne_inl
  · intro e he
    obtain ⟨p,rfl⟩ := (mem_radialEdges cut v e).mp he
    exact ⟨radial_src cut v p,Sum.inl_ne_inr⟩
  · intro e he
    obtain ⟨s,_,rfl⟩ := (mem_spokeEdges cut v e).mp he
    exact Sum.inl_ne_inr
  · intro e he
    obtain ⟨s,hv,rfl⟩ := (mem_spokeEdges cut v e).mp he
    let p : cut.PortAt (.inl v) := ⟨(.inr s,false),congrArg Sum.inl hv⟩
    exact ⟨radial cut v p,(mem_radialEdges cut v _).mpr ⟨p,rfl⟩,rfl⟩
  · intro e he f hf
    obtain ⟨s,_,rfl⟩ := (mem_spokeEdges cut v e).mp he
    rcases List.mem_append.mp hf with hr | hs
    · obtain ⟨p,rfl⟩ := (mem_radialEdges cut v f).mp hr
      exact Sum.inl_ne_inr
    · obtain ⟨t,_,rfl⟩ := (mem_spokeEdges cut v f).mp hs
      intro same
      cases congrArg Prod.snd (Sum.inl_injective same)
  · rw [List.map_append]
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · unfold radialEdges
      rw [List.map_map]
      exact (Finset.nodup_toList _).map
        (fun _ _ h => Subtype.ext (Sum.inl_injective h))
    · unfold spokeEdges
      rw [List.map_map]
      exact (Finset.nodup_toList _).map (fun _ _ h =>
        Sum.inr_injective (congrArg Prod.fst (Sum.inl_injective h)))
    · intro x hx y hx' same
      subst y
      obtain ⟨e,he,read⟩ := List.mem_map.mp hx
      obtain ⟨f,hf,read'⟩ := List.mem_map.mp hx'
      obtain ⟨p,rfl⟩ := (mem_radialEdges cut v e).mp he
      obtain ⟨s,_,rfl⟩ := (mem_spokeEdges cut v f).mp hf
      have eq : p.val = (.inr s,true) := Sum.inl_injective (read.trans read'.symm)
      have h := p.property
      rw [eq] at h
      cases h

private theorem tree_vertex (v : V) (x : PatchedVertex E R V) :
    x ∈ (patchedGraph cut).rootedEdgeVertexSet (root v) (tree cut v) ↔
      collapse src dst ports x = v := by
  simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_insert_iff, tree, List.mem_append]
  constructor
  · rintro (rfl | ⟨e,he,hx⟩)
    · rfl
    rcases he with hr | hs
    · obtain ⟨p,rfl⟩ := (mem_radialEdges cut v e).mp hr
      rcases hx with rfl | rfl
      · rfl
      · exact portVariable_of_left cut p
    · obtain ⟨s,hv,rfl⟩ := (mem_spokeEdges cut v e).mp hs
      rcases hx with rfl | rfl <;> exact hv
  · intro hv
    rcases x with ⟨e | ⟨u,i⟩,b⟩ | ⟨w,z⟩
    · let p : cut.PortAt (.inl v) := ⟨(.inl e,b),by
        cases b <;> exact congrArg Sum.inl hv⟩
      exact Or.inr ⟨radial cut v p,Or.inl ((mem_radialEdges cut v _).mpr ⟨p,rfl⟩),Or.inr rfl⟩
    · exact Or.inr ⟨spoke cut (u,i),Or.inr ((mem_spokeEdges cut v _).mpr ⟨(u,i),hv,rfl⟩),
        by cases b; exact Or.inl rfl; exact Or.inr rfl⟩
    · cases w with
      | inl w => cases z; exact Or.inl (congrArg root hv)
      | inr u => exact z.elim

end Forest

def MixedTrianglePlanarExpansion.keep : IncidenceEdge E R → PatchedEdge cut
  | .inl e => .inl (.inl e)
  | .inr (u,i) => .inr ⟨.inr u,i⟩

private theorem keep_injective : Function.Injective (keep cut) := by
  rintro (e | ⟨u,i⟩) (f | ⟨v,j⟩) h
  · exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective h))
  · cases h
  · cases h
  · have eq := Sum.inr_injective h
    have huv := Sum.inr_injective (congrArg Sigma.fst eq)
    subst v
    exact congrArg Sum.inr (congrArg (Prod.mk u) (Sigma.mk.inj_iff.mp eq).2.eq)

private theorem quotient_eq_expandedGraph :
    (patchedGraph cut).quotientGraph (collapse src dst ports) (keep cut) =
      expandedGraph src dst ports := by
  apply congrArg₂ PlanarHom.MultiGraph.mk
  · funext e
    rcases e with e | ⟨u,i⟩
    · rfl
    · change collapse src dst ports (cut.embedPatchVertex PatchVertex (.inr u)
          ((patchGraph cut (.inr u)).src i)) = ports u i
      rw [patchGraph_triangle_src]
      rfl
  · funext e
    rcases e with e | ⟨u,i⟩
    · rfl
    · change collapse src dst ports (cut.embedPatchVertex PatchVertex (.inr u)
          ((patchGraph cut (.inr u)).dst i)) = ports u (finRotate 3 i)
      rw [patchGraph_triangle_dst]
      rfl

private theorem expandedGraph_planar_of_patched [Fintype V] [Fintype E] [Fintype R]
    (plane : (patchedGraph cut).Planar) : (expandedGraph src dst ports).Planar := by
  classical
  let (v : V ⊕ R) : Finite (PatchEdge cut v) := by
    cases v with
    | inl v => exact Finite.of_injective (fun p : cut.PortAt (.inl v) => p.val) Subtype.val_injective
    | inr u => change Finite (Fin 3); infer_instance
  let (v : V ⊕ R) : Finite (PatchVertex v) := by
    cases v with
    | inl v => exact (inferInstance : Finite Unit)
    | inr u => exact (inferInstance : Finite Empty)
  obtain ⟨D⟩ := plane.exists_polygonalDrawing
  rw [← quotient_eq_expandedGraph cut]
  apply D.planar_quotient_of_separated_trees root (tree cut) (tree_rooted cut)
  · intro v w distinct
    apply Set.disjoint_left.mpr
    intro x hv hw
    exact distinct (((tree_vertex cut v x).mp hv).symm.trans ((tree_vertex cut w x).mp hw))
  · intro v
    exact ⟨root v,rfl⟩
  · exact keep_injective cut
  · intro x y
    simp only [D.drawing.point_mem_drawnTreeSupport_iff, tree_vertex]
    constructor
    · intro h
      exact Or.inr ⟨collapse src dst ports y,h,rfl⟩
    · rintro (rfl | ⟨_,hx,hy⟩)
      · rfl
      · exact hx.trans hy.symm
  · intro f v h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p,eq⟩ := (mem_radialEdges cut v _).mp h
      rcases f with f | ⟨u,i⟩ <;> cases eq
    · obtain ⟨s,_,eq⟩ := (mem_spokeEdges cut v _).mp h
      rcases f with f | ⟨u,i⟩ <;> cases eq

/-- Every planar incidence graph has a planar literal cycle expansion.
The output uses only the original variables and keeps all its isolates. -/
theorem expandedGraph_planar [Fintype V] [Fintype E] [Fintype R]
    (plane : (incidenceGraph src dst ports).Planar) : (expandedGraph src dst ports).Planar := by
  obtain ⟨D⟩ := plane
  obtain ⟨r,positive,small⟩ := D.exists_vertex_radius
  exact expandedGraph_planar_of_patched (D.trimming positive small)
    (patchedGraph_planar _ positive small)

namespace ExpansionTree

/-- The root representing an original variable in the trimmed graph. -/
abbrev vertex (v : V) : PatchedVertex E R V := root v

/-- The original variable at the end of a port's incidence tree. -/
abbrev owner (x : PatchedVertex E R V) : V := collapse src dst ports x

/-- The radix and spoke edge occurrences contracted to a variable. -/
abbrev edges [Fintype E] [Fintype R] (v : V) : List (PatchedEdge cut) := tree cut v

/-- The patched graph has a rooted insertion order at each vertex. -/
theorem rooted [Fintype E] [Fintype R] (v : V) :
    (patchedGraph cut).RootedInsertionOrder (vertex (E := E) (R := R) v) (edges cut v) :=
  tree_rooted cut v

/-- Lift the surviving binary and triangle-sided occurrences. -/
abbrev kept : IncidenceEdge E R → PatchedEdge cut := keep cut

/-- A kept edge is never among the patch edges at a vertex. -/
theorem kept_notMem [Fintype E] [Fintype R] (f : IncidenceEdge E R) (v : V) :
    kept cut f ∉ edges cut v := by
  intro h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨p,eq⟩ := (mem_radialEdges cut v _).mp h
    rcases f with f | ⟨u,i⟩ <;> cases eq
  · obtain ⟨s,_,eq⟩ := (mem_spokeEdges cut v _).mp h
    rcases f with f | ⟨u,i⟩ <;> cases eq

/-- The quotient of the patched graph by its owners is the original graph. -/
theorem quotient :
    (patchedGraph cut).quotientGraph (owner (src := src) (dst := dst) (ports := ports)) (kept cut) =
      expandedGraph src dst ports :=
  quotient_eq_expandedGraph cut

end ExpansionTree

end SymPlGH.MixedTriangles
