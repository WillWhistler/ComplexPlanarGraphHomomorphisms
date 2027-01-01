module

public import PlanarHom.PlanarityLRCanonicalInitialLegPairs

/-!
# Order between selected-tree edges and initial padded legs

When the tree source and port host are distinct vertices at one DFS depth,
their contour blocks are disjoint. The tree return dart and initial leg's
port dart remain in the same respective blocks.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalTreeInitialLegOrder.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalTreeInitialLegOrder

theorem componentCanonicalPaddedHeight_tree_initial_leg_order
    (e : componentTreeEdge g base)
    (pk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hinit : pk.val.2 = componentTreeDepth g base
      (componentPortHost g hg base pk.val.1))
    (hline : componentTreeDepth g base
        ((componentSelectedTree g hg base).src e) = pk.val.2)
    (hne : (componentSelectedTree g hg base).src e ≠
      componentPortHost g hg base pk.val.1) :
    (componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inl e)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) →
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inl e)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr pk))) ∧
    (componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inl e)) →
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inl e))) := by
  let u := (componentSelectedTree g hg base).src e
  let v := componentPortHost g hg base pk.val.1
  have hdepth : componentTreeDepth g base u =
      componentTreeDepth g base v := hline.trans hinit
  have hmem_tree := componentTree_reverse_mem_fullWord
    g hg base (selectedBits g) e
  have hmem_port := mem_componentFullWord_of_port g hg
    (selectedBits g) base pk.val.1.property
  constructor
  · intro hs
    have hs' : componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) u) <
      componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) v) := by
      simpa only [u, v, componentCanonicalPaddedHeight_tree_src,
        componentCanonicalPaddedHeight_initial_leg_src g hg base pk hinit]
        using hs
    have hd := componentVertexAnchors_disjoint_order g hg base
      u v hdepth hne hmem_tree hmem_port
      (source_desc_reverse_tree g hg base e)
      (Or.inl rfl) hs'
    rw [componentCanonicalPaddedHeight_tree_dst g hg base e,
      componentCanonicalPaddedHeight_leg_dst g hg base pk]
    exact hd
  · intro hs
    have hs' : componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) v) <
      componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) u) := by
      simpa only [u, v, componentCanonicalPaddedHeight_tree_src,
        componentCanonicalPaddedHeight_initial_leg_src g hg base pk hinit]
        using hs
    have hd := componentVertexAnchors_disjoint_order g hg base
      v u hdepth.symm hne.symm hmem_port hmem_tree
      (Or.inl rfl) (source_desc_reverse_tree g hg base e) hs'
    rw [componentCanonicalPaddedHeight_tree_dst g hg base e,
      componentCanonicalPaddedHeight_leg_dst g hg base pk]
    exact hd

end PlanarHom.PlanarityLRRealization
