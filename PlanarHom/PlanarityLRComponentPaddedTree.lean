module

public import PlanarHom.PlanarityLRPaddedTreeGluing
public import PlanarHom.PlanarityLRDrawnTree
public import PlanarHom.PlanarityLRChildInduction

/-!
# The actual selected DFS component as a padded exterior graph

Vertices and selected-tree edge occurrences are restricted to one computed
DFS component. Every named non-tree contour port has its original host in
that component. Padded leg paths place all such ports at depth `g.vertices`.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRRawConstraints PlanarityLRConstraints
open PlanarityDepthFirstSearch

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRComponentPaddedTree.selectedBits := (decideAligned g).2
open PlanarityLRComponentPaddedTree

/-- Original vertices in the computed component of the selected base dart. -/
def componentTreeVertex : Type _ :=
  {v : Fin g.vertices //
    componentRoot g v.val = componentRoot g (dartHost g base)}

/-- Actual selected-tree occurrences in that computed component. -/
def componentTreeEdge : Type _ :=
  {e : Fin g.edges.length //
    isTree g e.val = true ∧
      componentRoot g (source g e.val) =
        componentRoot g (dartHost g base)}

/-- The selected DFS tree with original vertex and edge indices retained. -/
def componentSelectedTree :
    MultiGraph (componentTreeVertex g base) (componentTreeEdge g base) where
  src e :=
    ⟨⟨source g e.val.val,
      (source_target_valid g hg e.val.isLt).1⟩,
      e.property.2⟩
  dst e :=
    ⟨⟨target g e.val.val,
      (source_target_valid g hg e.val.isLt).2⟩,
      (tree_componentRoot g hg e.property.1).symm.trans e.property.2⟩

/-- The original host of a computed non-tree contour port. -/
def componentPortHost (p : NonTreePort g hg base) :
    componentTreeVertex g base :=
  ⟨⟨dartHost g p.val, dartHost_valid g hg p.val⟩,
    ((mem_componentPortWord g hg (selectedBits g) base p.val).mp
      p.property).1.symm⟩

/-- DFS height of an original component vertex. -/
def componentTreeDepth (v : componentTreeVertex g base) : ℕ :=
  height g v.val.val

/-- Actual selected-tree edges advance exactly one DFS depth. -/
theorem componentSelectedTree_step (e : componentTreeEdge g base) :
    componentTreeDepth g base
        ((componentSelectedTree g hg base).dst e) =
      componentTreeDepth g base
        ((componentSelectedTree g hg base).src e) + 1 :=
  tree_height_succ g hg e.property.1

/-- A selected-tree target has exactly its saved DFS parent occurrence. -/
theorem componentSelectedTree_dst_injective :
    Function.Injective (componentSelectedTree g hg base).dst := by
  intro e f h
  have ht : target g e.val.val = target g f.val.val :=
    congrArg (fun v : componentTreeVertex g base => v.val.val) h
  have he := (tree_source_parent g hg e.property.1).2.1
  have hf := (tree_source_parent g hg f.property.1).2.1
  apply Subtype.ext
  apply Fin.ext
  calc
    e.val.val = parentEdge g (target g e.val.val) := he.symm
    _ = parentEdge g (target g f.val.val) := by rw [ht]
    _ = f.val.val := hf

/-- Every original component vertex is strictly before the common port
boundary line. -/
theorem componentTreeDepth_lt_vertices (v : componentTreeVertex g base) :
    componentTreeDepth g base v < g.vertices :=
  height_lt_vertices g v.val.isLt

/-- The actual component tree with one padded leg for each computed port. -/
def componentPaddedTree :
    MultiGraph
      (NonTreePort g hg base ⊕
        (componentTreeVertex g base ⊕
          MultiGraph.paddedLegNode
            (componentPortHost g hg base)
            (componentTreeDepth g base) g.vertices))
      (componentTreeEdge g base ⊕
        MultiGraph.paddedLegEdge
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices) :=
  MultiGraph.paddedTreePorts (componentSelectedTree g hg base)
    (componentPortHost g hg base) (componentTreeDepth g base) g.vertices

theorem componentPaddedTree_dst_injective :
    Function.Injective (componentPaddedTree g hg base).dst :=
  MultiGraph.paddedTreePorts_dst_injective
    (componentSelectedTree g hg base)
    (componentPortHost g hg base)
    (componentTreeDepth g base) g.vertices
    (componentSelectedTree_dst_injective g hg base)

end
end PlanarHom.PlanarityLRRealization
