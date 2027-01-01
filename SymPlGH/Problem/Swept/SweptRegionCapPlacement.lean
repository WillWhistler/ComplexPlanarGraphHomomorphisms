module

public import SymPlGH.Problem.Swept.SweptCellOriginalPieces
public import SymPlGH.Problem.DisjointExactVertexDisks
public import SymPlGH.Problem.Original.OriginalEdgeStrips
public import SymPlGH.Problem.Body.BodyResidualEdgeCores
public import SymPlGH.Problem.Swept.SweptCellBodyComponent
public import SymPlGH.Problem.Measured.MeasuredBodyFirstLead
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import SymPlGH.Problem.Swept.SweptCellCurrentLead

/-!
# The cap placement of a selected old component

The component, its thickened spanning tree, and its cap word use
one measured cut drawing. The exterior leads are precisely the
old ports of that component at the swept rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn BodyContour SymPlGH.Source
open RadialPottsAssemblyGeometry CirclePoleChart

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)]

/-- The genuine geometric cap contour and all the names read on it. -/
structure SweptRegionCapPlacement (root : V ⊕ E) where
  vertexRoom : (V ⊕ E) → Set Plane
  plates : ∀ v, ExactDrawingVertexDisk D.subdivide v (vertexRoom v)
  edgeRoom : (E × Bool) → Set Plane
  bands : ∀ e, ExactDrawingEdgeStrip plates e (edgeRoom e)
  tree : SelectedSubgraph G.subdivide
  remaining : Finset (E × Bool)
  retained : Finset (D.SweptCutPort W)
  treeChart : Plane ≃ₜ Plane
  basedChart : Plane ≃ₜ Plane
  base : Plane
  darts : List (Dart (E × Bool))
  portName : Dart (E × Bool) → Dart (E × Bool) ⊕ D.SweptCutPort W
  contour : BodyContour (E × Bool) (D.SweptCutPort W)
  sites : tree.vertices = (D.sweptRegionComponent W root).vertices
  edges : tree.edges ∪ ↑remaining = (D.sweptRegionComponent W root).edges
  rootIn : root ∈ tree.vertices
  acyclic : NamedEdgeForest G.subdivide.src G.subdivide.dst tree.edges
  connected : ∀ v ∈ tree.vertices, tree.Reachable root v
  residual : ∀ e ∈ remaining, e ∉ tree.edges
  treeDisk : homeomorphicClosedDisk treeChart = selectedRibbon plates bands tree
  diskInside : homeomorphicClosedDisk treeChart ⊆ interior (homeomorphicClosedDisk W)
  diskRead : homeomorphicClosedDisk basedChart = homeomorphicClosedDisk treeChart
  measuredWord : BasedRimWord (originalDartCutPoint plates) D.subdivide.support
    (frontier (homeomorphicClosedDisk treeChart)) base darts
  atBase : roundDiskChart basedChart (1,0) = base
  portNames : contour.ports = darts.map portName
  remainingRead : contour.remaining = remaining
  portPoint : ∀ a, originalPortPoints plates (D.sweptCutOutgoing W) (portName a) = originalDartCutPoint plates a
  leadRoster : ∀ p, Sum.inr p ∈ contour.ports ↔ p ∈ retained
  leadsOnBody : ∀ p, p ∈ retained ↔ (G.subdivide.dartPair p.val).1 ∈ (D.sweptRegionComponent W root).vertices
  schedule : AdjacentCaps contour remaining.card
  platesApart : Pairwise (fun v w => Disjoint (plates v).disk (plates w).disk)
  stripSupport : ∀ e, D.subdivide.support ∩ (bands e).closedStrip = range (edgeCorePath plates e)

namespace SweptRegionCapPlacement

variable {D W} {root : V ⊕ E} (P : D.SweptRegionCapPlacement W root)

end SweptRegionCapPlacement

end PlanarHom.MultiGraph.PlaneDrawing

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set unitInterval Kasteleyn PlaneDrawing

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)

variable [Finite V] [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
