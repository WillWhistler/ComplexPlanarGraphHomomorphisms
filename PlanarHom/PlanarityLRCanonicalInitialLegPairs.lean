module

public import PlanarHom.PlanarityLRCanonicalInitialLegRanks

/-!
# Order between initial padded port legs

Initial leg edges from distinct hosts preserve the order of those hosts'
contour anchors, since their destination port darts remain in disjoint
equal-depth DFS contour blocks.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalInitialLegPairs.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalInitialLegPairs

theorem componentCanonicalPaddedHeight_initial_legs_order
    (pk qk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hpinit : pk.val.2 = componentTreeDepth g base
      (componentPortHost g hg base pk.val.1))
    (hqinit : qk.val.2 = componentTreeDepth g base
      (componentPortHost g hg base qk.val.1))
    (hline : pk.val.2 = qk.val.2)
    (hne : componentPortHost g hg base pk.val.1 ≠
      componentPortHost g hg base qk.val.1)
    (hsource : componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr qk))) :
    componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr qk)) := by
  let u := componentPortHost g hg base pk.val.1
  let v := componentPortHost g hg base qk.val.1
  have hdepth : componentTreeDepth g base u =
      componentTreeDepth g base v :=
    hpinit.symm.trans (hline.trans hqinit)
  have hsource' : componentFullHeight g hg (selectedBits g) base
      (componentVertexAnchor g hg base (selectedBits g) u) <
      componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) v) := by
    simpa only [u, v,
      componentCanonicalPaddedHeight_initial_leg_src g hg base pk hpinit,
      componentCanonicalPaddedHeight_initial_leg_src g hg base qk hqinit]
      using hsource
  have hport : componentFullHeight g hg (selectedBits g) base
      pk.val.1.val < componentFullHeight g hg (selectedBits g) base
        qk.val.1.val := by
    apply componentVertexAnchors_disjoint_order g hg base
      u v hdepth hne
      (mem_componentFullWord_of_port g hg (selectedBits g)
        base pk.val.1.property)
      (mem_componentFullWord_of_port g hg (selectedBits g)
        base qk.val.1.property)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hsource'
  rw [componentCanonicalPaddedHeight_leg_dst g hg base pk,
    componentCanonicalPaddedHeight_leg_dst g hg base qk]
  exact hport

end PlanarHom.PlanarityLRRealization
