module

public import PlanarHom.PlanarityLRCanonicalTreePairOrder
public import PlanarHom.PlanarityLRPortPrefixFree

/-!
# Order between a selected-tree edge and a continuing port leg

A continuing port leg retains the rank of its non-tree dart. If its host is
shallower than a selected-tree source on the same depth line, that dart is
outside the source's contour block. The tree destination remains in that
block, so neither ordering can reverse.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityDepthFirstSearch
open PlanarityLRConstraints PlanarityRotationCode

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalTreeLegOrder.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalTreeLegOrder

/-- Both strict source orders persist at the destinations for a selected
tree edge and a port leg already beyond its original host. -/
theorem componentCanonicalPaddedHeight_tree_continuing_leg_order
    (e : componentTreeEdge g base)
    (pk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hline : componentTreeDepth g base
        ((componentSelectedTree g hg base).src e) = pk.val.2)
    (hnext : componentTreeDepth g base
      (componentPortHost g hg base pk.val.1) < pk.val.2) :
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
  let a := componentVertexAnchor g hg base (selectedBits g)
    ((componentSelectedTree g hg base).src e)
  let b := reversePerm _ (typedOutward g e.val)
  let c := pk.val.1.val
  have hmem_a := componentVertexAnchor_mem_fullWord
    g hg base (selectedBits g) ((componentSelectedTree g hg base).src e)
  have hmem_b := componentTree_reverse_mem_fullWord
    g hg base (selectedBits g) e
  have hmem_c := mem_componentFullWord_of_port g hg (selectedBits g)
    base pk.val.1.property
  have hcport : isTree g (eraseDart c).1 = false :=
    ((mem_componentPortWord g hg (selectedBits g) base c).mp
      pk.val.1.property).2
  have hroot : componentRoot g (source g e.val.val) =
      componentRoot g (host g (eraseDart c)) := by
    calc
      componentRoot g (source g e.val.val) =
          componentRoot g (dartHost g base) := e.property.2
      _ = componentRoot g (dartHost g c) :=
        ((mem_componentPortWord g hg (selectedBits g) base c).mp
          pk.val.1.property).1
      _ = componentRoot g (host g (eraseDart c)) := rfl
  have hdepth : height g (host g (eraseDart c)) <
      height g (source g e.val.val) := by
    have h := hnext
    rw [← hline] at h
    simpa only [componentTreeDepth, componentPortHost,
      componentSelectedTree, dartHost] using h
  have horders := contourKey_subtree_order_vs_shallower_port
    g hg (selectedBits g) (u := source g e.val.val)
    (a := eraseDart a) (b := eraseDart b) (c := eraseDart c)
    (source_target_valid g hg e.val.isLt).1
    a.1.isLt b.1.isLt c.1.isLt hcport hroot hdepth
    (by
      rw [← dartHost,
        componentVertexAnchor_host g hg base (selectedBits g)
          ((componentSelectedTree g hg base).src e)]
      exact Or.inl rfl)
    (source_desc_reverse_tree g hg base e)
  constructor
  · intro hs
    have hskey : contourKey g (selectedBits g) (eraseDart a) <
        contourKey g (selectedBits g) (eraseDart c) := by
      apply (componentFullHeight_lt_iff_key_lt g hg (selectedBits g)
        base hmem_a hmem_c).mp
      simpa only [a, c, componentCanonicalPaddedHeight_tree_src,
        componentCanonicalPaddedHeight_leg_source_noninitial g hg base pk hnext]
        using hs
    rw [componentCanonicalPaddedHeight_tree_dst g hg base e,
      componentCanonicalPaddedHeight_leg_dst g hg base pk]
    exact componentFullHeight_strict g hg (selectedBits g) base
      hmem_b hmem_c (horders.1.mp hskey)
  · intro hs
    have hskey : contourKey g (selectedBits g) (eraseDart c) <
        contourKey g (selectedBits g) (eraseDart a) := by
      apply (componentFullHeight_lt_iff_key_lt g hg (selectedBits g)
        base hmem_c hmem_a).mp
      simpa only [a, c, componentCanonicalPaddedHeight_tree_src,
        componentCanonicalPaddedHeight_leg_source_noninitial g hg base pk hnext]
        using hs
    rw [componentCanonicalPaddedHeight_tree_dst g hg base e,
      componentCanonicalPaddedHeight_leg_dst g hg base pk]
    exact componentFullHeight_strict g hg (selectedBits g) base
      hmem_c hmem_b (horders.2.mp hskey)

end PlanarHom.PlanarityLRRealization
