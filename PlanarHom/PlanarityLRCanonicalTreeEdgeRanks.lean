module

public import PlanarHom.PlanarityLRCanonicalLegContinuationOrder

/-!
# Canonical full-contour ranks of selected tree edges

The destination of a selected DFS tree edge is anchored at the incoming
dart of exactly that edge. This identifies the endpoint rank used by the
layered drawing with an explicit dart in the computed contour word.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityDepthFirstSearch
open PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalTreeEdgeRanks.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalTreeEdgeRanks

/-- The canonical anchor at a selected-tree target is the returning dart of
that very tree occurrence. -/
theorem componentVertexAnchor_selectedTree_dst
    (e : componentTreeEdge g base) :
    componentVertexAnchor g hg base (selectedBits g)
        ((componentSelectedTree g hg base).dst e) =
      reversePerm _ (typedOutward g e.val) := by
  have ht := tree_source_parent g hg e.property.1
  have hpos : 0 < height g (target g e.val.val) := ht.2.2
  simp [componentVertexAnchor, componentSelectedTree, hpos, ht.2.1]

/-- The drawn endpoint of a selected-tree edge uses the full contour rank
of its returning dart. -/
theorem componentCanonicalPaddedHeight_tree_dst
    (e : componentTreeEdge g base) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inl e)) =
      componentFullHeight g hg (selectedBits g) base
        (reversePerm _ (typedOutward g e.val)) := by
  simp [componentPaddedTree, MultiGraph.paddedTreePorts,
    componentCanonicalPaddedHeight,
    componentVertexAnchor_selectedTree_dst g hg base e]

/-- The drawn start of a selected-tree edge uses the vertex anchor at its
actual source. -/
theorem componentCanonicalPaddedHeight_tree_src
    (e : componentTreeEdge g base) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inl e)) =
      componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g)
          ((componentSelectedTree g hg base).src e)) := by
  rfl

end PlanarHom.PlanarityLRRealization
