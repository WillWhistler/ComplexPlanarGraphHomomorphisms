module

public import PlanarHom.PlanarityLRCanonicalPaddedHeight

/-!
# Order along continuing padded port legs

After a port leg leaves its original host, each intermediate source and its
next destination have the same full contour rank as that port. Thus pairs of
continuing leg edges preserve strict vertical order automatically.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalLegContinuationOrder.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalLegContinuationOrder

/-- Every padded-leg destination carries its port's full contour rank. -/
theorem componentCanonicalPaddedHeight_leg_dst
    (pk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr pk)) =
      componentFullHeight g hg (selectedBits g) base pk.val.1.val := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  by_cases hd : k + 1 = g.vertices
  · simp [componentPaddedTree, MultiGraph.paddedTreePorts,
      componentCanonicalPaddedHeight, hd]
  · simp [componentPaddedTree, MultiGraph.paddedTreePorts,
      componentCanonicalPaddedHeight, hd]

/-- Once past the host, the source also carries the same port rank. -/
theorem componentCanonicalPaddedHeight_leg_source_noninitial
    (pk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hnext : componentTreeDepth g base
      (componentPortHost g hg base pk.val.1) < pk.val.2) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) =
      componentFullHeight g hg (selectedBits g) base pk.val.1.val := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  change componentTreeDepth g base
    (componentPortHost g hg base p) < k at hnext
  have hs : k ≠ componentTreeDepth g base
      (componentPortHost g hg base p) := by omega
  simp [componentPaddedTree, MultiGraph.paddedTreePorts,
    componentCanonicalPaddedHeight, hs]

/-- Two continuing port legs preserve the strict order of their sources at
their destinations. -/
theorem componentCanonicalPaddedHeight_continuing_legs_order
    (pk qk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hp : componentTreeDepth g base
      (componentPortHost g hg base pk.val.1) < pk.val.2)
    (hq : componentTreeDepth g base
      (componentPortHost g hg base qk.val.1) < qk.val.2)
    (hsource : componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr qk))) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr qk)) := by
  rw [componentCanonicalPaddedHeight_leg_source_noninitial g hg base pk hp,
    componentCanonicalPaddedHeight_leg_source_noninitial g hg base qk hq]
    at hsource
  rwa [componentCanonicalPaddedHeight_leg_dst g hg base pk,
    componentCanonicalPaddedHeight_leg_dst g hg base qk]

end PlanarHom.PlanarityLRRealization
