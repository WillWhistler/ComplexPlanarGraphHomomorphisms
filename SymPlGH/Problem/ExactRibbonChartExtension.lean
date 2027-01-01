module

public import SymPlGH.Problem.DisjointExactVertexDisks
public import SymPlGH.Problem.Original.OriginalStripCapOpposition
public import SymPlGH.Problem.RimVertexHalfDisks
public import SymPlGH.Problem.PairedOriginalEdgeStrips
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.Arc.ArcSweepHalfWindow
/-!
# Extend one fixed exact disk to the original ribbon atlas

The selected radial disk is kept literally. All other vertex
disks avoid it. The exact original edge cores then give disjoint
positive strips and measured cap rows throughout the drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlaneOrientation RadialPottsAssemblyGeometry RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {site : V} {U : Set Plane} (B : ExactDrawingVertexDisk D site U)

/-- All exact chart resources of the same original drawing. -/
structure ExactRibbonAtlas (D : PlaneDrawing G) where
  vertex : ∀ v, ExactDrawingVertexDisk D v univ
  strip : ∀ e, ExactDrawingEdgeStrip (fun v => (vertex v).rayAligned) e univ
  vertexPositive : ∀ v, planeSign (vertex v).rayAligned.chart = 1
  disks : Pairwise fun v w => Disjoint (vertex v).disk (vertex w).disk
  stripPositive : ∀ e, planeSign (strip e).chart = 1
  strips : Pairwise fun e f => Disjoint (strip e).closedStrip (strip f).closedStrip
  exactCore : ∀ e, D.support ∩ (strip e).closedStrip = range (edgeCorePath (fun v => (vertex v).rayAligned) e)
  row : ∀ v, NumberedRimCapMeasure (vertex v).rayAligned.chart (outgoingRibbonCap strip v)

/-- The cap bit is computed from the original directed dart in
the positive atlas. A head reads the transverse slots in
reverse order and a tail reads them in forward order. -/
theorem ExactRibbonAtlas.reverseCap_of_dart (A : ExactRibbonAtlas D) (v : V)
    (a : {a : Dart E // (G.dartPair a).1 = v}) :
    (A.row v).reverseCap a = !a.val.2 := by
  rcases a with ⟨⟨e,s⟩,same⟩
  change (G.dartPair (e,s)).1 = v at same
  subst v
  have positive : planeSign (roundDiskChart (A.vertex (G.dartPair (e,s)).1).rayAligned.chart) = 1 := by
    rw [planeSign_roundDiskChart,A.vertexPositive]
  rw [ExactDrawingEdgeStrip.measuredCap_reverseCap_eq A.strip e s (A.row _) positive,A.stripPositive]
  cases s <;> simp [coordinateSign]

/-- Complete the given vertex disks in specified open corridors for
the actual edge cores. The strips keep their exact support reads. -/
theorem exists_ribbonAtlas_of_disjointDisks_in [Finite V] [Finite E]
    (C : ∀ v, ExactDrawingVertexDisk D v univ)
    (positive : ∀ v, planeSign (C v).rayAligned.chart = 1)
    (disks : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (allowed : E → Set Plane) (openAllowed : ∀ e, IsOpen (allowed e))
    (coreAllowed : ∀ e, range (edgeCorePath (fun v => (C v).rayAligned) e) ⊆ allowed e) :
    ∃ A : ExactRibbonAtlas D, A.vertex = C ∧ ∀ e, (A.strip e).closedStrip ⊆ allowed e := by
  obtain ⟨S,clear,core⟩ := exists_exactDrawingEdgeStrips (fun v => (C v).rayAligned) allowed openAllowed coreAllowed
  choose P same signed using fun e => (S e).exists_positiveStripChart
  let T (e : E) : ExactDrawingEdgeStrip (fun v => (C v).rayAligned) e univ :=
    { P e with within := fun _ _ _ _ => mem_univ _ }
  have shape (e : E) : (T e).closedStrip = (S e).closedStrip := same e
  have separated : Pairwise fun e f => Disjoint (T e).closedStrip (T f).closedStrip := by
    intro e f different
    rw [shape,shape]
    exact clear different
  let row (v : V) := Classical.choice (exists_placedRibbonCapMeasure T separated v)
  have exactCore (e : E) : D.support ∩ (T e).closedStrip = range (edgeCorePath (fun v => (C v).rayAligned) e) := by
    rw [shape]
    exact core e
  exact ⟨⟨C,T,positive,disks,signed,separated,exactCore,row⟩,rfl,fun e => (shape e).symm ▸ (S e).closedStrip_subset⟩

/-- Complete the given exact vertex disks to one literal strip atlas. -/
theorem exists_ribbonAtlas_of_disjointDisks [Finite V] [Finite E]
    (C : ∀ v, ExactDrawingVertexDisk D v univ)
    (positive : ∀ v, planeSign (C v).rayAligned.chart = 1)
    (disks : Pairwise fun v w => Disjoint (C v).disk (C w).disk) :
    ∃ A : ExactRibbonAtlas D, A.vertex = C := by
  obtain ⟨atlas,same,_⟩ := exists_ribbonAtlas_of_disjointDisks_in C positive disks
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  exact ⟨atlas,same⟩

end PlanarHom.MultiGraph.PlaneDrawing
