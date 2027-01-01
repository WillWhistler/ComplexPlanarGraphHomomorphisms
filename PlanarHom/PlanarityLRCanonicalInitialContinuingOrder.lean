module

public import PlanarHom.PlanarityLRCanonicalTreeInitialLegOrder

/-!
# Order between initial and continuing padded port legs

An initial leg source and destination lie in its host's contour block. A
continuing leg from a shallower host retains one port rank outside that
block, so either strict source order persists at the destinations.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints
open PlanarityDepthFirstSearch

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRCanonicalInitialContinuingOrder.selectedBits := (decideAligned g).2
open PlanarityLRCanonicalInitialContinuingOrder

theorem componentCanonicalPaddedHeight_initial_continuing_order
    (pk qk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hpinit : pk.val.2 = componentTreeDepth g base
      (componentPortHost g hg base pk.val.1))
    (hqnext : componentTreeDepth g base
      (componentPortHost g hg base qk.val.1) < qk.val.2)
    (hline : pk.val.2 = qk.val.2) :
    (componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr qk)) →
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr pk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr qk))) ∧
    (componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr qk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).src (.inr pk)) →
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr qk)) <
      componentCanonicalPaddedHeight g hg base (selectedBits g)
        ((componentPaddedTree g hg base).dst (.inr pk))) := by
  let u := componentPortHost g hg base pk.val.1
  have hmem_anchor := componentVertexAnchor_mem_fullWord
    g hg base (selectedBits g) u
  have hmem_p := mem_componentFullWord_of_port g hg
    (selectedBits g) base pk.val.1.property
  have hmem_q := mem_componentFullWord_of_port g hg
    (selectedBits g) base qk.val.1.property
  have hqport : isTree g qk.val.1.val.1.val = false :=
    ((mem_componentPortWord g hg (selectedBits g) base qk.val.1.val).mp
      qk.val.1.property).2
  have hroot : componentRoot g u.val.val =
      componentRoot g (dartHost g qk.val.1.val) := by
    calc
      componentRoot g u.val.val =
          componentRoot g (dartHost g base) := u.property
      _ = componentRoot g (dartHost g qk.val.1.val) :=
        ((mem_componentPortWord g hg (selectedBits g) base
          qk.val.1.val).mp qk.val.1.property).1
  have hdepth : height g (dartHost g qk.val.1.val) <
      height g u.val.val := by
    have h := hqnext
    rw [← hline, hpinit] at h
    simpa only [u, componentTreeDepth, componentPortHost] using h
  have horders := componentFullHeight_subtree_vs_shallower_port
    g hg (selectedBits g) base u.val.isLt
    hmem_anchor hmem_p hmem_q hqport hroot hdepth
    (by rw [componentVertexAnchor_host g hg base (selectedBits g) u]
        exact Or.inl rfl)
    (Or.inl rfl)
  constructor
  · intro hs
    have hs' : componentFullHeight g hg (selectedBits g) base
        (componentVertexAnchor g hg base (selectedBits g) u) <
      componentFullHeight g hg (selectedBits g) base qk.val.1.val := by
      simpa only [u,
        componentCanonicalPaddedHeight_initial_leg_src g hg base pk hpinit,
        componentCanonicalPaddedHeight_leg_source_noninitial g hg base qk hqnext]
        using hs
    rw [componentCanonicalPaddedHeight_leg_dst g hg base pk,
      componentCanonicalPaddedHeight_leg_dst g hg base qk]
    exact horders.1.mp hs'
  · intro hs
    have hs' : componentFullHeight g hg (selectedBits g) base
        qk.val.1.val < componentFullHeight g hg (selectedBits g) base
          (componentVertexAnchor g hg base (selectedBits g) u) := by
      simpa only [u,
        componentCanonicalPaddedHeight_initial_leg_src g hg base pk hpinit,
        componentCanonicalPaddedHeight_leg_source_noninitial g hg base qk hqnext]
        using hs
    rw [componentCanonicalPaddedHeight_leg_dst g hg base pk,
      componentCanonicalPaddedHeight_leg_dst g hg base qk]
    exact horders.2.mp hs'

end PlanarHom.PlanarityLRRealization
