module

public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Edge gauges as incident unary marks

For a fixed rectangular block, a diagonal gauge on every edge equals
the original block with one left and right unary mark per incidence.
The marked input records all parallel occurrences and leaves isolates
unmarked.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {leftColours rightColours : ℕ}
  (P : Presentation leftColours rightColours)
  (leftGauge : Fin leftColours → P.field.K)
  (rightGauge : Fin rightColours → P.field.K)

/-- The same block with two available unary side tables. -/
def gaugeFieldPresentation : Presentation leftColours rightColours :=
  { P with
    leftFields := [leftGauge]
    rightFields := [rightGauge] }

/-- Place one unary side-table mark at each edge incidence. -/
def incidenceGaugeInput (input : PlaneInput) :
    FieldedInput (gaugeFieldPresentation P leftGauge rightGauge) where
  graph := input
  leftMarks := fun vertex =>
    List.replicate (input.val.leftDegree vertex) ⟨0, by simp [gaugeFieldPresentation]⟩
  rightMarks := fun vertex =>
    List.replicate (input.val.rightDegree vertex) ⟨0, by simp [gaugeFieldPresentation]⟩

end SymPlGH.TwoSorted
