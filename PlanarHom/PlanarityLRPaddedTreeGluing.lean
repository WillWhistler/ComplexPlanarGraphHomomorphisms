module

public import PlanarHom.PlanarityLRLayeredTreeGluing
public import PlanarHom.PlaneDrawingPaddedTreePorts

/-!
# Padded DFS-tree ports attached to the computed LR matching

The exterior graph has the original tree edges and one explicit path from
each host to its named contour port. Depth and boundary hypotheses are
discharged by the padded graph construction. Its vertical placement and
monotone edge order remain the combinatorial input.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRConstraints

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRPaddedTreeGluing.selectedBits := (decideAligned g).2
open PlanarityLRPaddedTreeGluing

/-- The computed LR matching glues to a padded tree at the exact contour
port heights whenever the supplied vertical placement is monotone. -/
def nonTreeMatchingWithPaddedTreeDrawing
    (haccept : (decideAligned g).1 = true)
    {V E : Type*} (T : MultiGraph V E)
    (host : NonTreePort g hg base → V)
    (depth : V → ℕ) (boundary : ℕ)
    (hstep : ∀ e, depth (T.dst e) = depth (T.src e) + 1)
    (hinside : ∀ v, depth v < boundary)
    (height : (NonTreePort g hg base ⊕
      (V ⊕ MultiGraph.paddedLegNode host depth boundary)) → ℝ)
    (hpoint : ∀ u v,
      MultiGraph.paddedTreeDepth host depth boundary u =
        MultiGraph.paddedTreeDepth host depth boundary v →
      height u = height v → u = v)
    (horder : ∀ e f : E ⊕
        MultiGraph.paddedLegEdge host depth boundary,
      e ≠ f →
      MultiGraph.paddedTreeDepth host depth boundary
          ((MultiGraph.paddedTreePorts T host depth boundary).src e) =
        MultiGraph.paddedTreeDepth host depth boundary
          ((MultiGraph.paddedTreePorts T host depth boundary).src f) →
      (height ((MultiGraph.paddedTreePorts T host depth boundary).src e) ≤
          height ((MultiGraph.paddedTreePorts T host depth boundary).src f) ∧
        height ((MultiGraph.paddedTreePorts T host depth boundary).dst e) <
          height ((MultiGraph.paddedTreePorts T host depth boundary).dst f)) ∨
      (height ((MultiGraph.paddedTreePorts T host depth boundary).src f) ≤
          height ((MultiGraph.paddedTreePorts T host depth boundary).src e) ∧
        height ((MultiGraph.paddedTreePorts T host depth boundary).dst f) <
          height ((MultiGraph.paddedTreePorts T host depth boundary).dst e)))
    (hport : ∀ p, height (.inl p) =
      componentPortHeight g hg (selectedBits g) base p.val) :
    PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (MultiGraph.paddedTreePorts T host depth boundary)) := by
  exact nonTreeMatchingWithLayeredExteriorDrawing g hg base haccept
    (MultiGraph.paddedTreePorts T host depth boundary)
    (MultiGraph.paddedTreeDepth host depth boundary)
    height boundary
    (MultiGraph.paddedTreePorts_step T host depth boundary hstep)
    hpoint horder
    (MultiGraph.paddedTreePorts_edge_bound T host depth boundary hinside)
    (MultiGraph.paddedTreeDepth_port host depth boundary)
    hport
    (MultiGraph.paddedTreePorts_private_depth host depth boundary hinside)

end
end PlanarHom.PlanarityLRRealization
