module

public import PlanarHom.PlanarityLRCanonicalTreeEdgeRanks
public import PlanarHom.PlanarityLRDisjointBranchOrder
public import PlanarHom.PlanarityLRFullHeightKeyOrder

/-!
# Order of selected-tree edges from distinct sources

At one DFS depth, the source anchors of two selected-tree edges lie in
disjoint contour blocks. Their returning destination darts remain in the
same respective blocks, so the source order persists at the destinations.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityDepthFirstSearch
open PlanarityLRConstraints
open PlanarityRotationCode

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalTreePairOrder.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalTreePairOrder

include hg
theorem source_desc_reverse_tree
    (e : componentTreeEdge g base) :
    Desc g (source g e.val.val)
      (host g (eraseDart (reversePerm _ (typedOutward g e.val)))) := by
  rw [erase_reversePerm, erase_typedOutward,
    PlanarityRotationCode.host_reverse_outward]
  have ht := tree_source_parent g hg e.property.1
  have hv := (source_target_valid g hg e.val.isLt).2
  have hp := parentVertex_ancestor g hv ht.2.2
  exact Or.inr (by simpa only [ht.1] using hp)

/-- Canonical source ranks of selected-tree edges from distinct vertices
at the same depth retain their order at the returning destinations. -/
theorem componentCanonicalPaddedHeight_tree_pair_order
    (e f : componentTreeEdge g base)
    (hdepth : componentTreeDepth g base
        ((componentSelectedTree g hg base).src e) =
      componentTreeDepth g base
        ((componentSelectedTree g hg base).src f))
    (hne : (componentSelectedTree g hg base).src e ≠
      (componentSelectedTree g hg base).src f)
    (hsource : componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inl e)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inl f))) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inl e)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inl f)) := by
  let ae := componentVertexAnchor g hg base (selectedBits g)
    ((componentSelectedTree g hg base).src e)
  let af := componentVertexAnchor g hg base (selectedBits g)
    ((componentSelectedTree g hg base).src f)
  let de := reversePerm _ (typedOutward g e.val)
  let df := reversePerm _ (typedOutward g f.val)
  have heval : source g e.val.val < g.vertices :=
    (source_target_valid g hg e.val.isLt).1
  have hfval : source g f.val.val < g.vertices :=
    (source_target_valid g hg f.val.isLt).1
  have hroot : componentRoot g (source g e.val.val) =
      componentRoot g (source g f.val.val) :=
    e.property.2.trans f.property.2.symm
  have hdepth' : height g (source g e.val.val) =
      height g (source g f.val.val) := by
    simpa only [componentTreeDepth, componentSelectedTree] using hdepth
  have hne' : source g e.val.val ≠ source g f.val.val := by
    intro h
    apply hne
    apply Subtype.ext
    apply Fin.ext
    exact h
  have hmem_ae := componentVertexAnchor_mem_fullWord
    g hg base (selectedBits g) ((componentSelectedTree g hg base).src e)
  have hmem_af := componentVertexAnchor_mem_fullWord
    g hg base (selectedBits g) ((componentSelectedTree g hg base).src f)
  have hmem_de := componentTree_reverse_mem_fullWord
    g hg base (selectedBits g) e
  have hmem_df := componentTree_reverse_mem_fullWord
    g hg base (selectedBits g) f
  have hkey_source : contourKey g (selectedBits g) (eraseDart ae) <
      contourKey g (selectedBits g) (eraseDart af) := by
    apply (componentFullHeight_lt_iff_key_lt g hg (selectedBits g) base
      hmem_ae hmem_af).mp
    simpa only [ae, af,
      componentCanonicalPaddedHeight_tree_src] using hsource
  have hkey_dest : contourKey g (selectedBits g) (eraseDart de) <
      contourKey g (selectedBits g) (eraseDart df) := by
    apply contourKey_disjoint_depth_blocks_order g hg (selectedBits g)
      (a := eraseDart ae) (a' := eraseDart de)
      (b := eraseDart af) (b' := eraseDart df)
      heval hfval hroot hdepth' hne'
      ae.1.isLt de.1.isLt af.1.isLt df.1.isLt
    · rw [← dartHost,
        componentVertexAnchor_host g hg base (selectedBits g)
          ((componentSelectedTree g hg base).src e)]
      exact Or.inl rfl
    · exact source_desc_reverse_tree g hg base e
    · rw [← dartHost,
        componentVertexAnchor_host g hg base (selectedBits g)
          ((componentSelectedTree g hg base).src f)]
      exact Or.inl rfl
    · exact source_desc_reverse_tree g hg base f
    · exact hkey_source
  rw [componentCanonicalPaddedHeight_tree_dst g hg base e,
    componentCanonicalPaddedHeight_tree_dst g hg base f]
  exact componentFullHeight_strict g hg (selectedBits g) base
    hmem_de hmem_df hkey_dest

end PlanarHom.PlanarityLRRealization
