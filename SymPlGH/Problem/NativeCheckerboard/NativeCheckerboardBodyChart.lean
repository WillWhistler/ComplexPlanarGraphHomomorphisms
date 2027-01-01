module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyStepOccurrences
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyStepMarks
public import SymPlGH.Problem.Marked.MarkedSeriesOccurrenceChart

/-!
# Read the entire recursively placed body in its flat roster

Each successor uses the same physical split, head and tail as
the operator. The exact occurrence chart preserves the fields
and the complete exterior contour at every degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardBodyWire

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

set_option maxHeartbeats 1300000 in
/-- The incidence chart of the next body. -/
def bodyChartSucc {n : ℕ} (C : BodyIncidenceChart D n) : BodyIncidenceChart D (n+1) := by
  let structureChart := (D.splitAt n).seriesOccurrenceChart (a := 2) (b := 4) (c := 3+checkerboardSiteArity
      n) (rightProduct D n) (bodyGraph D (n+1))
    (placedBodyStep D C) (placedStepEdges D C) (placedStepEdges_src D C) (placedStepEdges_dst D C)
    (bodyTag D (n+1)) (placedBodyStep_tag_left D C) (placedBodyStep_tag_right D C)
    (bodyLeftWord D (n+1)) (bodyRightWord D (n+1))
    (placedBodyStep_marks D C false) (placedBodyStep_marks D C true)
  refine ⟨structureChart,?_⟩
  intro i
  exact ((D.splitAt n).seriesOccurrenceChart_port (a := 2) (b := 4) (c := 3+checkerboardSiteArity n) (rightProduct D n)
      (bodyGraph D (n+1))
    (placedBodyStep D C) (placedStepEdges D C) (placedStepEdges_src D C) (placedStepEdges_dst D C)
    (bodyTag D (n+1)) (placedBodyStep_tag_left D C) (placedBodyStep_tag_right D C)
    (bodyLeftWord D (n+1)) (bodyRightWord D (n+1))
    (placedBodyStep_marks D C false) (placedBodyStep_marks D C true) i).trans
      (placedBodyStep_exterior D C i)

/-- Read the literal mark lists, edge occurrences and port order
of the actual body in the named roster at every degree. -/
def bodyChart : (n : ℕ) → BodyIncidenceChart D n
  | 0 => bodyChartZero D
  | n+1 => bodyChartSucc D (bodyChart n)

end SymPlGH.Record.CheckerboardSiteCoupon
