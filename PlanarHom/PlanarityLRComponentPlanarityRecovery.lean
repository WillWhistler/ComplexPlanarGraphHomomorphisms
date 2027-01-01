module

public import PlanarHom.PaddedTreePortsPlanarityRecovery
public import PlanarHom.PlanarityLRInputOrientation
public import PlanarHom.PlanarityLRCanonicalPaddedHeight
public import PlanarHom.PlanarityLRCanonicalPaddedOrder

/-!
# Recovering the original DFS component from its padded drawing

The padded paths can be contracted simultaneously. The retained edge
partition reindexes to the DFS-oriented component, and selective curve
reversal restores the input code's occurrence directions.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRConstraints

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

/-- A drawing of the padded tree and non-tree matching proves planarity of
the original component with its literal input occurrence directions. -/
theorem componentGraph_planar_of_padded
    (hPadded : (MultiGraph.glueAtBoundary
      (nonTreeMatching g hg base)
      (componentPaddedTree g hg base)).Planar) :
    (componentGraph g hg (componentRoot g (dartHost g base))).Planar := by
  classical
  letI : Finite (NonTreePort g hg base) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Finite (componentTreeVertex g base) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Finite (NonTreeOccurrence g hg base) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Finite (componentTreeEdge g base) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let M := nonTreeMatching g hg base
  let T := componentSelectedTree g hg base
  let host := componentPortHost g hg base
  let depth := componentTreeDepth g base
  have hbase : (MultiGraph.attachInsideToTree M T host).Planar :=
    MultiGraph.attachInsideToTree_planar_of_padded M T host depth g.vertices
      (componentTreeDepth_lt_vertices g base)
      (componentSelectedTree_dst_injective g hg base) hPadded
  have hdir : (componentDirectedGraph g hg base).Planar := by
    rw [← componentRetainedGraph_reindex_eq_directedGraph g hg base]
    exact (MultiGraph.planar_reindex_iff
      (MultiGraph.attachInsideToTree M T host)
      (Equiv.refl _) (componentRetainedEdgeEquiv g hg base)).2 hbase
  exact componentGraph_planar_of_directed g hg base hdir

/-- The remaining strict contour-order comparison is enough to turn an
accepted LR computation into a drawing of its original component. -/
theorem componentGraph_planar_of_accept_strictSource
    (haccept : (decideAligned g).1 = true)
    (hstrict : ComponentCanonicalPaddedStrictSourceOrder g hg base) :
    (componentGraph g hg (componentRoot g (dartHost g base))).Planar :=
  componentGraph_planar_of_padded g hg base
    ⟨nonTreeMatchingCanonicalPaddedDrawing_of_strictSource
      g hg base haccept hstrict⟩

/-- Acceptance of the concrete LR constraints produces a plane drawing
of the original input-oriented DFS component. -/
theorem componentGraph_planar_of_accept
    (haccept : (decideAligned g).1 = true) :
    (componentGraph g hg (componentRoot g (dartHost g base))).Planar :=
  componentGraph_planar_of_accept_strictSource g hg base haccept
    (componentCanonicalPaddedStrictSourceOrder g hg base)

end PlanarHom.PlanarityLRRealization
