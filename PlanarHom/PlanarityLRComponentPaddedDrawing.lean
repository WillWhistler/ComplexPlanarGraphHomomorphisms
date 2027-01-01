module

public import PlanarHom.PlanarityLRComponentPaddedTree

/-!
# The selected DFS component with padded ports is geometrically sufficient

The exterior graph is the actual selected-tree component, with one path
for every computed contour port. Its depth facts are proved. A placement
with distinct same-depth positions and monotone edges glues to the literal
non-tree matching, yielding a public topological plane drawing of the union.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRConstraints

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

abbrev PlanarityLRComponentPaddedDrawing.selectedBits := (decideAligned g).2
open PlanarityLRComponentPaddedDrawing

/-- The exact depth on the component tree and its padded port legs. -/
def componentPaddedDepth :
    (NonTreePort g hg base ⊕
      (componentTreeVertex g base ⊕
        MultiGraph.paddedLegNode
          (componentPortHost g hg base)
          (componentTreeDepth g base) g.vertices)) → ℕ :=
  MultiGraph.paddedTreeDepth (componentPortHost g hg base)
    (componentTreeDepth g base) g.vertices

/-- A monotone vertical placement of the actual component's padded tree
completes the literal plane drawing with all non-tree occurrences. -/
def nonTreeMatchingWithComponentPaddedDrawing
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
      componentPortHeight g hg (selectedBits g) base p.val) :
    PlaneDrawing (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (componentPaddedTree g hg base)) := by
  exact nonTreeMatchingWithPaddedTreeDrawing g hg base haccept
    (componentSelectedTree g hg base)
    (componentPortHost g hg base)
    (componentTreeDepth g base) g.vertices
    (componentSelectedTree_step g hg base)
    (componentTreeDepth_lt_vertices g base)
    height hpoint horder hport

/-- The same supplied placement certifies ordinary topological planarity. -/
theorem componentPaddedTreeWithMatching_planar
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
      componentPortHeight g hg (selectedBits g) base p.val) :
    (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (componentPaddedTree g hg base)).Planar :=
  ⟨nonTreeMatchingWithComponentPaddedDrawing g hg base
    haccept height hpoint horder hport⟩

end
end PlanarHom.PlanarityLRRealization
