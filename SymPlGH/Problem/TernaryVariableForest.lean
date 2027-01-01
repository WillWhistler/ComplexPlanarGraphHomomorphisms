module

public import SymPlGH.Problem.Mixed.MixedTrianglePlanarExpansion
public import PlanarHom.IncidenceEmbedding
/-!
# The variable forest independent of ternary patches

Only the trimmed middle arcs and the variable-side spokes
are needed to contract the old variable trees. Their edge
lists are inherited from the literal cyclic expansion.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.IncidenceEmbedding

variable {X E Y F : Type} {G : MultiGraph X E} {H : MultiGraph Y F}
    (i : IncidenceEmbedding G H)

/-- If the mapped edges form a rooted insertion order at the image of the root, the original edges
    form one at the root. -/
theorem rootedInsertionOrder_of_map {r : X} {es : List E}
    (roots : H.RootedInsertionOrder (i.vertex r) (es.map i.edge)) :
    G.RootedInsertionOrder r es := by
  intro pre e post split
  have mapped : es.map i.edge = pre.map i.edge ++ i.edge e :: post.map i.edge := by
    rw [split,List.map_append,List.map_cons]
  obtain ⟨attached,nonroot,fresh⟩ := roots _ _ _ mapped
  simp only [i.src_eq,i.dst_eq] at attached nonroot
  refine ⟨?_,fun eq => nonroot (congrArg i.vertex eq),?_⟩
  · rcases attached with root | ⟨p,old,read⟩
    · exact Or.inl (i.vertex.injective root)
    · obtain ⟨q,qmem,rfl⟩ := List.mem_map.mp old
      rw [i.dst_eq] at read
      exact Or.inr ⟨q,qmem,i.vertex.injective read⟩
  · intro q qmem
    have h := fresh (i.edge q) (List.mem_map.mpr ⟨q,qmem,rfl⟩)
    simp only [i.src_eq,i.dst_eq] at h
    exact ⟨fun eq => h.1 (congrArg i.vertex eq),fun eq => h.2 (congrArg i.vertex eq)⟩

end PlanarHom.MultiGraph.IncidenceEmbedding

namespace SymPlGH.MixedTriangles.VariableForest

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {V E R : Type} {src dst : E → V} {ports : R → Fin 3 → V}
variable {D : PlaneDrawing (incidenceGraph src dst ports)} {radius : ℝ}
variable (cut : D.Trimming radius)

/-- The edges of the variable forest: the incidences and the radial star edges at the variables. -/
abbrev Edge := IncidenceEdge E R ⊕ (Σ v : V, cut.PortAt (.inl v))

/-- The embedding of the forest edges into the edges of the patched graph. -/
def toExpanded : Edge cut ↪ PatchedEdge cut where
  toFun
    | .inl e => .inl e
    | .inr ⟨v,p⟩ => .inr ⟨.inl v,p⟩
  inj' := by
    rintro (e | ⟨v,p⟩) (f | ⟨w,q⟩) h
    · cases h
      rfl
    · cases h
    · cases h
    · cases h
      rfl

/-- The variable forest, as a subgraph of the patched graph. -/
def graph : MultiGraph (PatchedVertex E R V) (Edge cut) where
  src e := (patchedGraph cut).src (toExpanded cut e)
  dst e := (patchedGraph cut).dst (toExpanded cut e)

/-- The embedding of the variable forest into the patched graph. -/
def intoExpanded : IncidenceEmbedding (graph cut) (patchedGraph cut) :=
  ⟨⟨id,fun _ _ h => h⟩,toExpanded cut,fun _ => rfl,fun _ => rfl⟩

def fromExpanded : PatchedEdge cut → Edge cut
  | .inl e => .inl e
  | .inr ⟨.inl v,p⟩ => .inr ⟨v,p⟩
  | .inr ⟨.inr u,i⟩ => .inl (.inr (u,i))

variable [Fintype E] [Fintype R]

/-- The forest edges of the expansion tree at a variable. -/
def edges (v : V) : List (Edge cut) := (ExpansionTree.edges cut v).map (fromExpanded cut)

/-- The expanded forest edges are the mapped trimmed edges. -/
theorem toExpanded_edges (v : V) :
    (edges cut v).map (toExpanded cut) = ExpansionTree.edges cut v := by
  rw [edges,List.map_map]
  calc
    _ = (ExpansionTree.edges cut v).map id := by
      apply List.map_congr_left
      intro e inTree
      rcases e with e | ⟨v' | u,i⟩
      · rfl
      · rfl
      · exact (ExpansionTree.kept_notMem cut (.inr (u,i)) v inTree).elim
    _ = _ := List.map_id _

/-- The expansion graph has a rooted insertion order at each vertex. -/
theorem rooted (v : V) :
    (graph cut).RootedInsertionOrder (ExpansionTree.vertex v) (edges cut v) := by
  apply (intoExpanded cut).rootedInsertionOrder_of_map
  change (patchedGraph cut).RootedInsertionOrder (ExpansionTree.vertex v) ((edges cut v).map (toExpanded cut))
  rw [toExpanded_edges]
  exact ExpansionTree.rooted cut v

end SymPlGH.MixedTriangles.VariableForest
