module

public import PlanarHom.PlanarityLRFullContourMatching
public import PlanarHom.PlanarityLRComponentPaddedDrawing

/-!
# The actual padded DFS component at full contour rank heights

The non-tree matching uses full contour ranks, so selected-tree dart
events and boundary ports share one ordered coordinate system. The padded
component drawing requires a monotone vertical placement of its
original vertices and leg nodes.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRConstraints

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRFullHeightPaddedTree.selectedBits := (decideAligned g).2
open PlanarityLRFullHeightPaddedTree

/-- A monotone placement at full contour ranks gives a literal drawing of
the accepted matching together with the actual padded selected component. -/
def nonTreeMatchingFullHeightWithComponentPaddedDrawing
    (haccept : (decideAligned g).1 = true)
    (height : (NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)) → ℝ)
    (hpoint : ∀ u v, componentPaddedDepth g hg base u =
      componentPaddedDepth g hg base v →
      height u = height v → u = v)
    (horder : ∀ e f : componentTreeEdge g base ⊕
        MultiGraph.paddedLegEdge
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices,
      e ≠ f →
      componentPaddedDepth g hg base
          ((componentPaddedTree g hg base).src e) =
        componentPaddedDepth g hg base
          ((componentPaddedTree g hg base).src f) →
      (height ((componentPaddedTree g hg base).src e) ≤
          height ((componentPaddedTree g hg base).src f) ∧
        height ((componentPaddedTree g hg base).dst e) <
          height ((componentPaddedTree g hg base).dst f)) ∨
      (height ((componentPaddedTree g hg base).src f) ≤
          height ((componentPaddedTree g hg base).src e) ∧
        height ((componentPaddedTree g hg base).dst f) <
          height ((componentPaddedTree g hg base).dst e)))
    (hport : ∀ p, height (.inl p) =
      componentFullHeight g hg (selectedBits g) base p.val) :
    PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (componentPaddedTree g hg base)) := by
  exact nonTreeMatchingWithLayeredExteriorFromDrawing g hg base
    (nonTreeMatchingFullHeightDrawing g hg base haccept)
    (fun p => componentFullHeight g hg (selectedBits g) base p.val)
    (nonTreeMatchingFullHeightDrawing_point g hg base haccept)
    (nonTreeMatchingFullHeightDrawing_right g hg base haccept)
    (componentPaddedTree g hg base)
    (componentPaddedDepth g hg base)
    height g.vertices
    (MultiGraph.paddedTreePorts_step
      (componentSelectedTree g hg base)
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices
      (componentSelectedTree_step g hg base))
    hpoint horder
    (MultiGraph.paddedTreePorts_edge_bound
      (componentSelectedTree g hg base)
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices
      (componentTreeDepth_lt_vertices g base))
    (MultiGraph.paddedTreeDepth_port
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices)
    hport
    (MultiGraph.paddedTreePorts_private_depth
      (componentPortHost g hg base)
      (componentTreeDepth g base) g.vertices
      (componentTreeDepth_lt_vertices g base))

end
end PlanarHom.PlanarityLRRealization
