module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageDrawingData
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinNumberedPassageGraph

/-!
# Assembling a plane drawing from the signed crossing placements

The trimmed straight segments on a single chord have disjoint open
intervals. Distinct chord interiors could meet only at an indexed
crossing, where the cell has replaced both original open pieces.
Different cells occupy disjoint balls. An incident straight segment
stays outside the cell's horizontal extent and an unrelated segment
misses its ball entirely.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein.PassageWidths

open PlanarHom.MultiGraph unitInterval

noncomputable section

variable {n : ℕ} {boundary : ParabolicBoundary n} (widths : PassageWidths boundary)
  {neighborhoods : boundary.CrossingNeighborhoods}
  (cells : ∀ site, CrossoverPlacement neighborhoods site (widths.halfWidth site))

private theorem segmentCurve_mem_chord (segment : PassageSegment boundary) (time : I) :
    widths.segmentCurve segment time ∈ (boundary.chord segment.1).straightSegment := by
  let x := widths.segmentAbscissa segment time
  obtain ⟨left, span, right⟩ := widths.segment_interval segment
  have a : widths.segmentStart segment ≤ x := by
    dsimp [x, segmentAbscissa]
    nlinarith [mul_nonneg time.property.1 (sub_nonneg.mpr span.le)]
  have b : x ≤ widths.segmentStop segment := by
    dsimp [x, segmentAbscissa]
    nlinarith [mul_nonneg (sub_nonneg.mpr time.property.2) (sub_nonneg.mpr span.le)]
  exact ⟨x, ⟨left.trans a, b.trans right⟩, rfl⟩

theorem segmentCurve_above (segment : PassageSegment boundary) (time : I) :
    (widths.segmentCurve segment time).1 ^ 2 ≤ (widths.segmentCurve segment time).2 := by
  obtain ⟨x, limits, point⟩ := widths.segmentCurve_mem_chord segment time
  rw [← point]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr limits.1) (sub_nonneg.mpr limits.2))

private theorem segmentCurve_strictlyAbove (segment : PassageSegment boundary) (time : I) (inside : Inside time) :
    (widths.segmentCurve segment time).1 ^ 2 < (widths.segmentCurve segment time).2 :=
  lt_add_of_pos_right _ ((boundary.chord segment.1).height_pos (widths.segmentAbscissa_inside_chord segment time inside))

private theorem segmentCurve_ne_cell (segment : PassageSegment boundary) (time : I) (inside : Inside time)
    (site : BoundaryCrossing n) (point : Plane)
    (inBall : point ∈ Metric.closedBall (boundary.crossingPoint site) (neighborhoods.radius site))
    (inExtent : point.1 ∈ Set.Icc (boundary.crossingAbscissa site - widths.halfWidth site)
      (boundary.crossingAbscissa site + widths.halfWidth site)) : widths.segmentCurve segment time ≠ point := by
  intro same
  by_cases incident : segment.1 = site.val.1 ∨ segment.1 = site.val.2
  · have x := congrArg Prod.fst same
    change widths.segmentAbscissa segment time = point.1 at x
    obtain ⟨start, stop⟩ := widths.segmentAbscissa_strict segment time inside
    rw [x] at start stop
    rcases widths.segment_avoids_incident_cell segment site incident with left | right
    · exact (not_lt_of_ge inExtent.1) (stop.trans_le left)
    · exact (not_lt_of_ge inExtent.2) (right.trans_lt start)
  · have disjoint := neighborhoods.avoidsOtherChords site segment.1
      (fun first => incident (Or.inl first)) (fun second => incident (Or.inr second))
    rw [← same] at inBall
    exact Set.disjoint_left.mp disjoint inBall (widths.segmentCurve_mem_chord segment time)

private theorem segmentInteriors_unique
    (first second : PassageSegment boundary) (s t : I) (sInside : Inside s) (tInside : Inside t)
    (same : widths.segmentCurve first s = widths.segmentCurve second t) : first = second ∧ s = t := by
  have abscissa := congrArg Prod.fst same
  change widths.segmentAbscissa first s = widths.segmentAbscissa second t at abscissa
  rcases first with ⟨first, i⟩
  rcases second with ⟨second, j⟩
  by_cases sameChord : first = second
  · subst second
    have sRange := widths.segmentAbscissa_strict ⟨first, i⟩ s sInside
    have tRange := widths.segmentAbscissa_strict ⟨first, j⟩ t tInside
    have index : i = j := by
      by_contra different
      rcases lt_or_gt_of_ne different with ordered | ordered
      · have separation := widths.segment_order first i j ordered
        exact (ne_of_lt (sRange.2.trans_le (separation.trans tRange.1.le))) abscissa
      · have separation := widths.segment_order first j i ordered
        exact (ne_of_lt (tRange.2.trans_le (separation.trans sRange.1.le))) abscissa.symm
    subst j
    exact ⟨rfl, Subtype.ext (widths.segmentAbscissa_injective _ abscissa)⟩
  · let x := widths.segmentAbscissa ⟨first, i⟩ s
    have left := widths.segmentAbscissa_inside_chord ⟨first, i⟩ s sInside
    have right := widths.segmentAbscissa_inside_chord ⟨second, j⟩ t tInside
    rw [← abscissa] at right
    have h := congrArg Prod.snd same
    change x ^ 2 + (boundary.chord first).height x =
      (widths.segmentAbscissa ⟨second, j⟩ t) ^ 2 +
        (boundary.chord second).height (widths.segmentAbscissa ⟨second, j⟩ t) at h
    rw [← abscissa] at h
    obtain ⟨site, agrees, xRead⟩ := boundary.exists_crossingSite_of_meet sameChord ⟨left, right, add_left_cancel h⟩
    have incident : first = site.val.1 ∨ first = site.val.2 := by
      rcases agrees with ⟨one, _⟩ | ⟨_, two⟩
      · exact Or.inl one.symm
      · exact Or.inr two.symm
    have interval := widths.segmentAbscissa_strict ⟨first, i⟩ s sInside
    change widths.segmentStart ⟨first, i⟩ < x ∧ x < widths.segmentStop ⟨first, i⟩ at interval
    rcases widths.segment_avoids_incident_cell ⟨first, i⟩ site incident with before | after
    all_goals exfalso; linarith [widths.widthPositive site]

private theorem local_point_not_boundary (site : BoundaryCrossing n) (vertex : CrossoverVertex) (port : Fin n) :
    (cells site).drawing.point vertex ≠ (boundary.position port, (boundary.position port) ^ 2) := by
  intro equal
  have upper := neighborhoods.above site _ ((cells site).pointBall vertex)
  rw [equal] at upper
  exact (lt_irrefl _) upper

theorem vertexPoint_injective : Function.Injective (widths.vertexPoint cells) := by
  intro first second same
  rcases first with first | ⟨site, first⟩ <;> rcases second with second | ⟨other, second⟩
  · exact congrArg Sum.inl (boundary.position.injective (congrArg Prod.fst same))
  · exact (widths.local_point_not_boundary cells other second first same.symm).elim
  · exact (widths.local_point_not_boundary cells site first second same).elim
  · by_cases atSame : site = other
    · subst other
      exact congrArg (fun v => Sum.inr (site, v)) ((cells site).drawing.point_injective same)
    · have firstBall := (cells site).pointBall first
      have secondBall := (cells other).pointBall second
      change (cells site).drawing.point first = (cells other).drawing.point second at same
      rw [same] at firstBall
      exact (Set.disjoint_left.mp (neighborhoods.disjoint atSame) firstBall secondBall).elim

theorem edgeCurve_interiors_unique (first second : PassageEdge boundary)
    (s t : I) (sInside : Inside s) (tInside : Inside t)
    (same : widths.edgeCurve cells first s = widths.edgeCurve cells second t) : first = second ∧ s = t := by
  rcases first with first | ⟨site, first⟩ <;> rcases second with second | ⟨other, second⟩
  · obtain ⟨edge, time⟩ := widths.segmentInteriors_unique first second s t sInside tInside same
    exact ⟨congrArg Sum.inl edge, time⟩
  · exact (widths.segmentCurve_ne_cell first s sInside other _
      ((cells other).curveBall second t) ((cells other).curveExtent second t) same).elim
  · exact (widths.segmentCurve_ne_cell second t tInside site _
      ((cells site).curveBall first s) ((cells site).curveExtent first s) same.symm).elim
  · by_cases atSame : site = other
    · subst other
      obtain ⟨edge, time⟩ := (cells site).drawing.interior_injective first second s t sInside tInside same
      exact ⟨congrArg (fun e => Sum.inr (site, e)) edge, time⟩
    · have firstBall := (cells site).curveBall first s
      have secondBall := (cells other).curveBall second t
      change (cells site).drawing.curve first s = (cells other).drawing.curve second t at same
      rw [same] at firstBall
      exact (Set.disjoint_left.mp (neighborhoods.disjoint atSame) firstBall secondBall).elim

theorem edgeCurve_interior_avoids (edge : PassageEdge boundary)
    (time : I) (inside : Inside time) (vertex : PassageVertex n) :
    widths.edgeCurve cells edge time ≠ widths.vertexPoint cells vertex := by
  rcases edge with edge | ⟨site, edge⟩ <;> rcases vertex with port | ⟨other, vertex⟩
  · intro equal
    have upper := widths.segmentCurve_strictlyAbove edge time inside
    change widths.segmentCurve edge time = (boundary.position port, (boundary.position port) ^ 2) at equal
    rw [equal] at upper
    exact (lt_irrefl _) upper
  · exact widths.segmentCurve_ne_cell edge time inside other _
      ((cells other).pointBall vertex) ((cells other).pointExtent vertex)
  · intro equal
    have upper := neighborhoods.above site _ ((cells site).curveBall edge time)
    change (cells site).drawing.curve edge time = (boundary.position port, (boundary.position port) ^ 2) at equal
    rw [equal] at upper
    exact (lt_irrefl _) upper
  · by_cases atSame : site = other
    · subst other
      exact (cells site).drawing.interior_avoids edge time inside vertex
    · intro equal
      have left := (cells site).curveBall edge time
      have right := (cells other).pointBall vertex
      change (cells site).drawing.curve edge time = (cells other).drawing.point vertex at equal
      rw [equal] at left
      exact Set.disjoint_left.mp (neighborhoods.disjoint atSame) left right

/-- The complete signed passage graph is drawn by composing the local
placements and trimmed straight segments. -/
def passageDrawing : PlaneDrawing boundary.passageGraph where
  point := widths.vertexPoint cells
  point_injective := widths.vertexPoint_injective cells
  curve := widths.edgeCurve cells
  curve_zero := widths.edgeCurve_zero cells
  curve_one := widths.edgeCurve_one cells
  interior_injective := widths.edgeCurve_interiors_unique cells
  interior_avoids := widths.edgeCurve_interior_avoids cells

/-- The signed construction preserves the increasing external order
when its parabolic boundary is taken to the matching half-plane. -/
def numberedPassageDrawing {K : Type} [Field K] (matrix : Matrix (Fin n) (Fin n) K) :
    (boundary.numberedPassageGraph matrix).OrderedHalfPlaneDrawing :=
  boundary.numberedPassageGraph_halfPlaneOfParabola matrix (widths.passageDrawing cells)
    (fun _ => rfl)
    (by
      rintro (port | ⟨site, vertex⟩)
      · exact le_rfl
      · exact (neighborhoods.above site _ ((cells site).pointBall vertex)).le)
    (by
      rintro (edge | ⟨site, edge⟩) time
      · exact widths.segmentCurve_above edge time
      · exact (neighborhoods.above site _ ((cells site).curveBall edge time)).le)

end

end SymPlGH.Bridge.CaiGorenstein.PassageWidths

namespace SymPlGH.Bridge.CaiGorenstein.ParabolicBoundary

/-- Arbitrarily small placements of the signed cell give a drawing of
the full passage graph. A single global spacing bound accommodates
all of the individually chosen widths. -/
theorem numberedPassageDrawing_nonempty_of_local {n : ℕ} (boundary : ParabolicBoundary n)
    {K : Type} [Field K] (matrix : Matrix (Fin n) (Fin n) K)
    (place : ∀ (neighborhoods : boundary.CrossingNeighborhoods) (site : BoundaryCrossing n)
      (bound : ℝ), 0 < bound →
      ∃ halfWidth, 0 < halfWidth ∧ halfWidth ≤ bound ∧ Nonempty (CrossoverPlacement neighborhoods site halfWidth)) :
    Nonempty (boundary.numberedPassageGraph matrix).OrderedHalfPlaneDrawing := by
  obtain ⟨neighborhoods⟩ := boundary.crossingNeighborhoods_nonempty
  obtain ⟨bound, positive, gap⟩ := boundary.exists_passageSpacing
  choose halfWidth localPositive localBound placement using fun site => place neighborhoods site bound positive
  let widths : PassageWidths boundary := ⟨halfWidth, bound, positive, localPositive, localBound, gap⟩
  exact ⟨widths.numberedPassageDrawing (fun site => Classical.choice (placement site)) matrix⟩

end SymPlGH.Bridge.CaiGorenstein.ParabolicBoundary
