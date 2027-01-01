module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageGraph
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageSpacing

/-!
# The clipped abscissa intervals of the signed passages

An external end uses its original coordinate. A segment leaving or
approaching a crossing uses the right or left end of that cell's
horizontal extent. The finite spacing proof gives positive gaps
between neighboring cells on every chord.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

noncomputable section

/-- Positive local widths together with a common bound below half the
separation of any distinct boundary or crossing abscissas. -/
structure PassageWidths {n : ℕ} (boundary : ParabolicBoundary n) where
  halfWidth : BoundaryCrossing n → ℝ
  bound : ℝ
  boundPositive : 0 < bound
  widthPositive : ∀ site, 0 < halfWidth site
  widthLe : ∀ site, halfWidth site ≤ bound
  gap : ∀ first ∈ boundary.abscissas, ∀ second ∈ boundary.abscissas,
    first < second → first + 2 * bound < second

namespace PassageWidths

variable {n : ℕ} {boundary : ParabolicBoundary n} (widths : PassageWidths boundary)

/-- Abscissa of the old left endpoint or the previous cell’s departure port. -/
def segmentStart (segment : PassageSegment boundary) : ℝ :=
  let order := boundary.orderedCrossings segment.1
  if zero : segment.2.val = 0 then boundary.position segment.1.val.1
  else
    let site := (order.sites ⟨segment.2.val - 1, by
      change segment.2.val - 1 < (boundary.orderedCrossings segment.1).count
      have bound := segment.2.isLt
      omega⟩).val
    boundary.crossingAbscissa site + widths.halfWidth site

/-- Abscissa of the next cell’s arrival port or the old right endpoint. -/
def segmentStop (segment : PassageSegment boundary) : ℝ :=
  let order := boundary.orderedCrossings segment.1
  if next : segment.2.val < order.count then
    let site := (order.sites ⟨segment.2.val, next⟩).val
    boundary.crossingAbscissa site - widths.halfWidth site
  else boundary.position segment.1.val.2

/-- Every clipped segment has positive span and lies within its
original chord's full abscissa interval. -/
theorem segment_interval (segment : PassageSegment boundary) :
    (boundary.chord segment.1).left ≤ widths.segmentStart segment ∧
      widths.segmentStart segment < widths.segmentStop segment ∧
      widths.segmentStop segment ≤ (boundary.chord segment.1).right := by
  let edge := segment.1
  let order := boundary.orderedCrossings edge
  let left := boundary.position edge.val.1
  let right := boundary.position edge.val.2
  let centre (i : Fin order.count) := boundary.crossingAbscissa (order.sites i).val
  let width (i : Fin order.count) := widths.halfWidth (order.sites i).val
  have endpoint := (boundary.chord edge).ordered
  have within (i : Fin order.count) : left < centre i ∧ centre i < right :=
    boundary.orderedCrossings_inside edge i
  have among (i : Fin order.count) : centre i ∈ boundary.abscissas := boundary.crossingAbscissa_mem_abscissas _
  have widthPos (i : Fin order.count) : 0 < width i := widths.widthPositive _
  have widthBound (i : Fin order.count) : width i ≤ widths.bound := widths.widthLe _
  have leftPresent := boundary.position_mem_abscissas edge.val.1
  have rightPresent := boundary.position_mem_abscissas edge.val.2
  change left ≤ _ ∧ _ < _ ∧ _ ≤ right
  by_cases start : segment.2.val = 0
  · simp only [segmentStart, dite_eq_left start, segmentStop]
    split_ifs with next
    · let i : Fin order.count := ⟨segment.2.val, next⟩
      change left ≤ left ∧ left < centre i - width i ∧ centre i - width i ≤ right
      have gap := widths.gap left leftPresent (centre i) (among i) (within i).1
      exact ⟨le_rfl, by linarith [widths.boundPositive, widthBound i],
        by linarith [(within i).2, widthPos i]⟩
    · exact ⟨le_rfl, endpoint, le_rfl⟩
  · simp only [segmentStart, dite_eq_right start, segmentStop]
    let before : Fin order.count := ⟨segment.2.val - 1, by
      have bound := segment.2.isLt
      change segment.2.val < order.count + 1 at bound
      omega⟩
    split_ifs with next
    · let after : Fin order.count := ⟨segment.2.val, next⟩
      change left ≤ centre before + width before ∧
        centre before + width before < centre after - width after ∧ centre after - width after ≤ right
      have indices : before < after := by
        change segment.2.val - 1 < segment.2.val
        omega
      have gap := widths.gap (centre before) (among before) (centre after) (among after) (order.increasing indices)
      exact ⟨by linarith [(within before).1, widthPos before],
        by linarith [widthBound before, widthBound after], by linarith [(within after).2, widthPos after]⟩
    · change left ≤ centre before + width before ∧ centre before + width before < right ∧ right ≤ right
      have gap := widths.gap (centre before) (among before) right rightPresent (within before).2
      exact ⟨by linarith [(within before).1, widthPos before],
        by linarith [widthBound before, widths.boundPositive], le_rfl⟩

/-- An incident cell's closed horizontal extent is outside the
interior of any of its chord's clipped segments. -/
theorem segment_avoids_incident_cell (segment : PassageSegment boundary) (site : BoundaryCrossing n)
    (incident : segment.1 = site.val.1 ∨ segment.1 = site.val.2) :
    widths.segmentStop segment ≤ boundary.crossingAbscissa site - widths.halfWidth site ∨
      boundary.crossingAbscissa site + widths.halfWidth site ≤ widths.segmentStart segment := by
  let order := boundary.orderedCrossings segment.1
  let index := order.sites.symm ⟨site, incident⟩
  have atIndex : (order.sites index).val = site :=
    congrArg Subtype.val (order.sites.apply_symm_apply ⟨site, incident⟩)
  have sitePresent := boundary.crossingAbscissa_mem_abscissas site
  by_cases after : index.val < segment.2.val
  · right
    have start : segment.2.val ≠ 0 := by omega
    let preceding : Fin order.count := ⟨segment.2.val - 1, by
      have bound := segment.2.isLt
      change segment.2.val < order.count + 1 at bound
      omega⟩
    have atStart : widths.segmentStart segment =
        boundary.crossingAbscissa (order.sites preceding).val + widths.halfWidth (order.sites preceding).val := by
      simp only [segmentStart, dite_eq_right start]
      rfl
    rw [atStart]
    have indices : index ≤ preceding := by
      change index.val ≤ segment.2.val - 1
      omega
    rcases lt_or_eq_of_le indices with strict | equal
    · have increasing := order.increasing strict
      dsimp only at increasing
      rw [atIndex] at increasing
      have gap := widths.gap _ sitePresent _ (boundary.crossingAbscissa_mem_abscissas _) increasing
      linarith [widths.widthLe site, widths.widthPositive (order.sites preceding).val, widths.boundPositive]
    · rw [← equal, atIndex]
  · left
    have next : segment.2.val < (boundary.orderedCrossings segment.1).count :=
      lt_of_le_of_lt (le_of_not_gt after) index.isLt
    let following : Fin order.count := ⟨segment.2.val, next⟩
    have atStop : widths.segmentStop segment =
        boundary.crossingAbscissa (order.sites following).val - widths.halfWidth (order.sites following).val := by
      simp only [segmentStop, dite_eq_left next]
      rfl
    rw [atStop]
    have indices : following ≤ index := le_of_not_gt after
    rcases lt_or_eq_of_le indices with strict | equal
    · have increasing := order.increasing strict
      dsimp only at increasing
      rw [atIndex] at increasing
      have gap := widths.gap _ (boundary.crossingAbscissa_mem_abscissas _) _ sitePresent increasing
      linarith [widths.widthLe site, widths.widthPositive (order.sites following).val, widths.boundPositive]
    · rw [equal, atIndex]

/-- Earlier segments of one chord are separated from later ones. -/
theorem segment_order (edge : BoundaryChord n)
    (first second : Fin ((boundary.orderedCrossings edge).count + 1)) (ordered : first < second) :
    widths.segmentStop ⟨edge, first⟩ ≤ widths.segmentStart ⟨edge, second⟩ := by
  let order := boundary.orderedCrossings edge
  have orderedNat : first.val < second.val := ordered
  have atFirst : first.val < (boundary.orderedCrossings edge).count := by
    have bound := second.isLt
    omega
  have nonzero : second.val ≠ 0 := by omega
  let before : Fin order.count := ⟨first.val, atFirst⟩
  let after : Fin order.count := ⟨second.val - 1, by
    have bound := second.isLt
    change second.val < order.count + 1 at bound
    omega⟩
  have indices : before ≤ after := by
    change first.val ≤ second.val - 1
    omega
  have increasing := order.increasing.monotone indices
  simp only [segmentStop, segmentStart, dite_eq_left atFirst, dite_eq_right nonzero]
  change boundary.crossingAbscissa (order.sites before).val - widths.halfWidth (order.sites before).val ≤
    boundary.crossingAbscissa (order.sites after).val + widths.halfWidth (order.sites after).val
  linarith [widths.widthPositive (order.sites before).val, widths.widthPositive (order.sites after).val]

end PassageWidths

end

end SymPlGH.Bridge.CaiGorenstein
