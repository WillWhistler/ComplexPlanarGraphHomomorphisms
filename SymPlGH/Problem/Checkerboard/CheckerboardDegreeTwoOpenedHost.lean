module

public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoTypedCoreClock
public import SymPlGH.Problem.Degree.DegreeTwoProjectedControlShore

/-!
# Open the host written by the actual degree-two payment
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record.ProjectedHostCornerContext

/-- The mark of the kept flag of a degree-two move. -/
abbrev degreeTwoKeepMark (step : FieldedCheckerboardStep) : LiveHostProjectorMark :=
  originalProjectedHostMark (degreeTwoStepFollowingHostProgram.run step)

/-- The mark of the removed flag of a degree-two move. -/
abbrev degreeTwoRemoveMark (step : FieldedCheckerboardStep) : LiveHostProjectorMark :=
  originalProjectedHostMark (degreeTwoStepAnchorProgram.run step)

/-- The mark of the centre flag of a degree-two move. -/
abbrev degreeTwoCentreMark (step : FieldedCheckerboardStep) : LiveHostProjectorMark :=
  originalProjectedHostMark (degreeTwoStepRootCutsProgram.run step).1

/-- The two exact endpoint openings and ordered arcs of one paid
host. The rear arc uses the unchanged original exterior word. -/
structure CheckerboardDegreeTwoOpenedHost
    (step : FieldedCheckerboardStep) (registry : List ℕ) (host : ProjectedHostTree)
    (arc : DegreeTwoWrappedArcsOutput) where
  first : ProjectedHostCornerContext
  second : ProjectedHostCornerContext
  tail : List LiveHostProjectorMark
  firstAt : host = first.atMark (degreeTwoKeepMark step)
  secondAt : (first.splitCornerStack registry.length).fill (degreeTwoKeepMark step) first.leafChoices =
    second.atMark (degreeTwoRemoveMark step)
  distinct : (projectedHostMarks host).Nodup
  order : projectedHostMarks host ~r degreeTwoKeepMark step :: degreeTwoCentreMark step :: degreeTwoRemoveMark step ::
      tail
  cut : BlackBigonProjectedFactorCut
    ((second.splitCornerStack (first.cornerStackRegistry registry).length).fill (degreeTwoRemoveMark step)
        second.leafChoices)
    (degreeTwoKeepMark step,degreeTwoRemoveMark step)
  middleMark : projectedHostMarks (projectedProduct cut.firstArc) = [degreeTwoCentreMark step]
  exteriorMarks : projectedHostMarks (projectedProduct cut.lastArc) = tail
  sameShore : (degreeTwoKeepMark step).1 = (degreeTwoRemoveMark step).1
  printed : arc.2 = ((second.cornerStackRegistry (first.cornerStackRegistry registry),
    ((second.splitCornerStack (first.cornerStackRegistry registry).length).fill
      (degreeTwoRemoveMark step) second.leafChoices).postorder, (first.splitCornerStack registry.length).visits,
    (second.splitCornerStack (first.cornerStackRegistry registry).length).visits),
    (projectedProduct cut.firstArc).postorder,(projectedProduct cut.lastArc).postorder)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev original (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram publicBoundaryDiscMap
  checkerboardDegreeTwoInputProgram degreeTwoPaidRootReplayProgram degreeTwoPaidWrappedReplayProgram
  degreeTwoWrappedArcsAtInputProgram degreeTwoWrappedArcsProgram degreeTwoOpenedFanFoldProgram

end SymPlGH.Record
