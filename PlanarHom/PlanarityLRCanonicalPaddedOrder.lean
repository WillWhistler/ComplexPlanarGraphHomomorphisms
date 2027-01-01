module

public import PlanarHom.PlanarityLRCanonicalInitialContinuingOrder

/-!
# Strict order of canonical padded DFS edges

Every depth-strip pair of padded edges preserves strict source order at
its destinations. The four endpoint types are selected-tree edges, initial
port-leg edges, continuing port-leg edges, and their mixed pairs.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

private abbrev selectedBits := (decideAligned g).2

@[simp] theorem componentPaddedDepth_tree_src
    (e : componentTreeEdge g base) :
    componentPaddedDepth g hg base
        ((componentPaddedTree g hg base).src (.inl e)) =
      componentTreeDepth g base
        ((componentSelectedTree g hg base).src e) := rfl

@[simp] theorem componentPaddedDepth_leg_src
    (pk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices) :
    componentPaddedDepth g hg base
        ((componentPaddedTree g hg base).src (.inr pk)) = pk.val.2 := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  by_cases hinit : k = componentTreeDepth g base
    (componentPortHost g hg base p)
  · simp [componentPaddedDepth, componentPaddedTree,
      MultiGraph.paddedTreePorts, MultiGraph.paddedTreeDepth, hinit]
  · simp [componentPaddedDepth, componentPaddedTree,
      MultiGraph.paddedTreePorts, MultiGraph.paddedTreeDepth, hinit]

theorem componentPaddedTree_initial_leg_src
    (pk : MultiGraph.paddedLegEdge
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    (hinit : pk.val.2 = componentTreeDepth g base
      (componentPortHost g hg base pk.val.1)) :
    (componentPaddedTree g hg base).src (.inr pk) =
      .inr (.inl (componentPortHost g hg base pk.val.1)) := by
  rcases pk with ⟨⟨p, k⟩, hk⟩
  change k = componentTreeDepth g base
    (componentPortHost g hg base p) at hinit
  simp [componentPaddedTree, MultiGraph.paddedTreePorts, hinit]

/-- The concrete full-contour rank placement satisfies the strict
different-source order condition for every padded edge pair. -/
theorem componentCanonicalPaddedStrictSourceOrder :
    ComponentCanonicalPaddedStrictSourceOrder g hg base := by
  intro e f hline hne hsource
  cases e with
  | inl e =>
      cases f with
      | inl f =>
          simp only [componentPaddedDepth_tree_src] at hline
          have hne' : (componentSelectedTree g hg base).src e ≠
              (componentSelectedTree g hg base).src f := by
            simpa [componentPaddedTree, MultiGraph.paddedTreePorts]
              using hne
          exact componentCanonicalPaddedHeight_tree_pair_order
            g hg base e f hline hne' hsource
      | inr pk =>
          simp only [componentPaddedDepth_tree_src,
            componentPaddedDepth_leg_src] at hline
          rcases eq_or_lt_of_le pk.property.1 with hpinit | hpnext
          · have hinit := hpinit.symm
            have hne' : (componentSelectedTree g hg base).src e ≠
                componentPortHost g hg base pk.val.1 := by
              rw [componentPaddedTree_initial_leg_src g hg base pk hinit]
                at hne
              simpa [componentPaddedTree, MultiGraph.paddedTreePorts]
                using hne
            exact (componentCanonicalPaddedHeight_tree_initial_leg_order
              g hg base e pk hinit hline hne').1 hsource
          · exact (componentCanonicalPaddedHeight_tree_continuing_leg_order
              g hg base e pk hline hpnext).1 hsource
  | inr pk =>
      cases f with
      | inl f =>
          simp only [componentPaddedDepth_leg_src,
            componentPaddedDepth_tree_src] at hline
          rcases eq_or_lt_of_le pk.property.1 with hpinit | hpnext
          · have hinit := hpinit.symm
            have hne' : (componentSelectedTree g hg base).src f ≠
                componentPortHost g hg base pk.val.1 := by
              have h := Ne.symm hne
              rw [componentPaddedTree_initial_leg_src g hg base pk hinit]
                at h
              simpa [componentPaddedTree, MultiGraph.paddedTreePorts]
                using h
            exact (componentCanonicalPaddedHeight_tree_initial_leg_order
              g hg base f pk hinit hline.symm hne').2 hsource
          · exact (componentCanonicalPaddedHeight_tree_continuing_leg_order
              g hg base f pk hline.symm hpnext).2 hsource
      | inr qk =>
          simp only [componentPaddedDepth_leg_src] at hline
          rcases eq_or_lt_of_le pk.property.1 with hpinit | hpnext
          · have hinit := hpinit.symm
            rcases eq_or_lt_of_le qk.property.1 with hqinit | hqnext
            · have hqinit' := hqinit.symm
              have hne' : componentPortHost g hg base pk.val.1 ≠
                  componentPortHost g hg base qk.val.1 := by
                rw [componentPaddedTree_initial_leg_src g hg base pk hinit,
                  componentPaddedTree_initial_leg_src g hg base qk hqinit']
                  at hne
                simpa using hne
              exact componentCanonicalPaddedHeight_initial_legs_order
                g hg base pk qk hinit hqinit' hline hne' hsource
            · exact (componentCanonicalPaddedHeight_initial_continuing_order
                g hg base pk qk hinit hqnext hline).1 hsource
          · rcases eq_or_lt_of_le qk.property.1 with hqinit | hqnext
            · exact (componentCanonicalPaddedHeight_initial_continuing_order
                g hg base qk pk hqinit.symm hpnext hline.symm).2 hsource
            · exact componentCanonicalPaddedHeight_continuing_legs_order
                g hg base pk qk hpnext hqnext hsource

/-- An accepted LR component has its canonical padded drawing at the
actual full-contour ranks. -/
def nonTreeMatchingCanonicalPaddedDrawing_of_accept
    (haccept : (decideAligned g).1 = true) :
    MultiGraph.PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (componentPaddedTree g hg base)) :=
  nonTreeMatchingCanonicalPaddedDrawing_of_strictSource
    g hg base haccept
    (componentCanonicalPaddedStrictSourceOrder g hg base)

end PlanarHom.PlanarityLRRealization
