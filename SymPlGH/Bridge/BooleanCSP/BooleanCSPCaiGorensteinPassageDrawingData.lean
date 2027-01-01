module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageBounds
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossingNeighborhoods

/-!
# The local crossover drawing interface and the complete passage curves

The four ends of each cell lie on its two old chord lines. Every
cell lies in its own closed ball and horizontal extent. The remaining
passage pieces are straight, with the clipped endpoints already
identified by the ordered crossing lists.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open PlanarHom.MultiGraph unitInterval

noncomputable section

/-- A signed cell at one crossing, with all four physical labelled
ports and the two ranges used to compose the global drawing. -/
structure CrossoverPlacement {n : ℕ} {boundary : ParabolicBoundary n}
    (neighborhoods : boundary.CrossingNeighborhoods) (site : BoundaryCrossing n) (halfWidth : ℝ) where
  drawing : PlaneDrawing (caiGorensteinCrossoverGraph ℚ).toMultiGraph
  firstArrival : drawing.point (.inl 0) =
    (boundary.chord site.val.1).straightPoint (boundary.crossingAbscissa site - halfWidth)
  secondArrival : drawing.point (.inl 1) =
    (boundary.chord site.val.2).straightPoint (boundary.crossingAbscissa site - halfWidth)
  firstDeparture : drawing.point (.inl 2) =
    (boundary.chord site.val.1).straightPoint (boundary.crossingAbscissa site + halfWidth)
  secondDeparture : drawing.point (.inl 3) =
    (boundary.chord site.val.2).straightPoint (boundary.crossingAbscissa site + halfWidth)
  pointBall : ∀ vertex, drawing.point vertex ∈ Metric.closedBall (boundary.crossingPoint site) (neighborhoods.radius site)
  curveBall : ∀ edge time, drawing.curve edge time ∈ Metric.closedBall (boundary.crossingPoint site) (neighborhoods.radius site)
  pointExtent : ∀ vertex, (drawing.point vertex).1 ∈
    Set.Icc (boundary.crossingAbscissa site - halfWidth) (boundary.crossingAbscissa site + halfWidth)
  curveExtent : ∀ edge time, (drawing.curve edge time).1 ∈
    Set.Icc (boundary.crossingAbscissa site - halfWidth) (boundary.crossingAbscissa site + halfWidth)

namespace CrossoverPlacement

variable {n : ℕ} {boundary : ParabolicBoundary n}
  {neighborhoods : boundary.CrossingNeighborhoods} {site : BoundaryCrossing n} {halfWidth : ℝ}
  (placement : CrossoverPlacement neighborhoods site halfWidth)

private theorem crossing_chords_distinct : site.val.1 ≠ site.val.2 := by
  intro same
  have ordered := site.property.1
  rw [same] at ordered
  exact (lt_irrefl _) ordered

theorem arrivalPoint (edge : BoundaryChord n) (incident : edge = site.val.1 ∨ edge = site.val.2) :
    placement.drawing.point (.inl (arrivalPort edge site)) =
      (boundary.chord edge).straightPoint (boundary.crossingAbscissa site - halfWidth) := by
  rcases incident with rfl | rfl
  · simpa [arrivalPort] using placement.firstArrival
  · simpa [arrivalPort, (crossing_chords_distinct (site := site)).symm] using placement.secondArrival

theorem departurePoint (edge : BoundaryChord n) (incident : edge = site.val.1 ∨ edge = site.val.2) :
    placement.drawing.point (.inl (departurePort edge site)) =
      (boundary.chord edge).straightPoint (boundary.crossingAbscissa site + halfWidth) := by
  rcases incident with rfl | rfl
  · simpa [departurePort] using placement.firstDeparture
  · simpa [departurePort, (crossing_chords_distinct (site := site)).symm] using placement.secondDeparture

end CrossoverPlacement

namespace PassageWidths

variable {n : ℕ} {boundary : ParabolicBoundary n} (widths : PassageWidths boundary)
  {neighborhoods : boundary.CrossingNeighborhoods}
  (cells : ∀ site, CrossoverPlacement neighborhoods site (widths.halfWidth site))

/-- The actual placement of the passage graph's vertices. -/
def vertexPoint : PassageVertex n → Plane
  | .inl port => (boundary.position port, (boundary.position port) ^ 2)
  | .inr (site, vertex) => (cells site).drawing.point vertex

/-- The abscissa along a clipped straight chord segment. -/
def segmentAbscissa (segment : PassageSegment boundary) (time : ℝ) : ℝ :=
  (1 - time) * widths.segmentStart segment + time * widths.segmentStop segment

theorem segmentAbscissa_strict (segment : PassageSegment boundary) (time : I)
    (inside : Inside time) :
    widths.segmentStart segment < widths.segmentAbscissa segment time ∧
      widths.segmentAbscissa segment time < widths.segmentStop segment := by
  have span := sub_pos.mpr (widths.segment_interval segment).2.1
  constructor
  · unfold segmentAbscissa
    nlinarith [mul_pos inside.1 span]
  · unfold segmentAbscissa
    nlinarith [mul_pos (sub_pos.mpr inside.2) span]

theorem segmentAbscissa_inside_chord (segment : PassageSegment boundary) (time : I)
    (inside : Inside time) : (boundary.chord segment.1).HasInteriorAbscissa (widths.segmentAbscissa segment time) := by
  have span := widths.segment_interval segment
  have interpolation := widths.segmentAbscissa_strict segment time inside
  exact ⟨span.1.trans_lt interpolation.1, interpolation.2.trans_le span.2.2⟩

theorem segmentAbscissa_injective (segment : PassageSegment boundary) :
    Function.Injective (widths.segmentAbscissa segment) := by
  intro t s equal
  have span := sub_pos.mpr (widths.segment_interval segment).2.1
  have zero : (t - s) * (widths.segmentStop segment - widths.segmentStart segment) = 0 := by
    unfold segmentAbscissa at equal
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right span.ne')

/-- One closed edge curve along the old straight chord. -/
def segmentCurve (segment : PassageSegment boundary) : C(I, Plane) :=
  ⟨fun time => (boundary.chord segment.1).straightPoint (widths.segmentAbscissa segment time), by
    change Continuous ((boundary.chord segment.1).straightPoint ∘
      (fun time : I => widths.segmentAbscissa segment time))
    apply (boundary.chord segment.1).continuous_straightPoint.comp
    unfold segmentAbscissa
    fun_prop⟩

/-- Curves of the printed graph, before its boundary is flattened. -/
def edgeCurve : PassageEdge boundary → C(I, Plane)
  | .inl segment => widths.segmentCurve segment
  | .inr (site, edge) => (cells site).drawing.curve edge

theorem vertexPoint_segmentSource (segment : PassageSegment boundary) :
    widths.vertexPoint cells (boundary.segmentSource segment) =
      (boundary.chord segment.1).straightPoint (widths.segmentStart segment) := by
  by_cases first : segment.2.val = 0
  · simp [ParabolicBoundary.segmentSource, segmentStart, first, vertexPoint, ParabolicChord.straightPoint,
      ParabolicChord.height, ParabolicBoundary.chord]
  · simp only [ParabolicBoundary.segmentSource, segmentStart, dite_eq_right first, vertexPoint]
    apply CrossoverPlacement.departurePoint
    exact ((boundary.orderedCrossings segment.1).sites _).property

theorem vertexPoint_segmentTarget (segment : PassageSegment boundary) :
    widths.vertexPoint cells (boundary.segmentTarget segment) =
      (boundary.chord segment.1).straightPoint (widths.segmentStop segment) := by
  by_cases endAtCrossing : segment.2.val < (boundary.orderedCrossings segment.1).count
  · simp only [ParabolicBoundary.segmentTarget, segmentStop, dite_eq_left endAtCrossing, vertexPoint]
    apply CrossoverPlacement.arrivalPoint
    exact ((boundary.orderedCrossings segment.1).sites _).property
  · simp [ParabolicBoundary.segmentTarget, segmentStop, endAtCrossing, vertexPoint, ParabolicChord.straightPoint,
      ParabolicChord.height, ParabolicBoundary.chord]

theorem edgeCurve_zero (edge : PassageEdge boundary) :
    widths.edgeCurve cells edge 0 = widths.vertexPoint cells (boundary.passageGraph.src edge) := by
  cases edge with
  | inl segment =>
      change (widths.segmentCurve segment) 0 = widths.vertexPoint cells (boundary.segmentSource segment)
      rw [widths.vertexPoint_segmentSource cells]
      simp [segmentCurve, segmentAbscissa]
  | inr gadget =>
      exact (cells gadget.1).drawing.curve_zero gadget.2

theorem edgeCurve_one (edge : PassageEdge boundary) :
    widths.edgeCurve cells edge 1 = widths.vertexPoint cells (boundary.passageGraph.dst edge) := by
  cases edge with
  | inl segment =>
      change (widths.segmentCurve segment) 1 = widths.vertexPoint cells (boundary.segmentTarget segment)
      rw [widths.vertexPoint_segmentTarget cells]
      simp [segmentCurve, segmentAbscissa]
  | inr gadget =>
      exact (cells gadget.1).drawing.curve_one gadget.2

end PassageWidths

end

end SymPlGH.Bridge.CaiGorenstein
