module

public import PlanarHom.PlanarityLRCanonicalTreeLegOrder
public import PlanarHom.PlanarityLRFullHeightBranchOrder

/-!
# Canonical ranks at the first edge of a padded port leg

The first leg edge starts at its original DFS host vertex, using that
vertex's selected full-contour anchor. Its destination uses the port dart.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints
open PlanarityDepthFirstSearch

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalInitialLegRanks.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalInitialLegRanks

theorem componentCanonicalPaddedHeight_initial_leg_src
    (pk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hinit : pk.val.2 = componentTreeDepth g base
      (componentPortHost g hg base pk.val.1)) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) =
      componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g)
          (componentPortHost g hg base pk.val.1)) := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  change k = componentTreeDepth g base
    (componentPortHost g hg base p) at hinit
  simp [componentPaddedTree, MultiGraph.paddedTreePorts,
    componentCanonicalPaddedHeight, hinit]

/-- Distinct original vertices at one DFS depth keep their full-contour
anchor order when each anchor is replaced by a dart in its subtree. -/
theorem componentVertexAnchors_disjoint_order
    (u v : componentTreeVertex g base)
    (hdepth : componentTreeDepth g base u =
      componentTreeDepth g base v)
    (hne : u ≠ v)
    {a b : Dart (Fin g.edges.length)}
    (ha : a ∈ componentFullWord g hg (selectedBits g) base)
    (hb : b ∈ componentFullWord g hg (selectedBits g) base)
    (hda : Desc g u.val.val (dartHost g a))
    (hdb : Desc g v.val.val (dartHost g b))
    (hsource : componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) u) <
      componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) v)) :
    componentFullHeight g hg (selectedBits g) base a <
      componentFullHeight g hg (selectedBits g) base b := by
  have hne' : u.val.val ≠ v.val.val := by
    intro h
    exact hne (Subtype.ext (Fin.ext h))
  apply componentFullHeight_disjoint_depth_blocks_order
    g hg (selectedBits g) base u.val.isLt v.val.isLt
    (u.property.trans v.property.symm) hdepth hne'
    (componentVertexAnchor_mem_fullWord g hg base (selectedBits g) u)
    ha
    (componentVertexAnchor_mem_fullWord g hg base (selectedBits g) v)
    hb
  · rw [componentVertexAnchor_host g hg base (selectedBits g) u]
    exact Or.inl rfl
  · exact hda
  · rw [componentVertexAnchor_host g hg base (selectedBits g) v]
    exact Or.inl rfl
  · exact hdb
  · exact hsource

end PlanarHom.PlanarityLRRealization
