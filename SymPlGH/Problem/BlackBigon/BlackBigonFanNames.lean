module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanRead
public import SymPlGH.Problem.Live.LiveRootContourOrbit

/-!
# Both tag-one fans retain original physical names

The based contour drops its own retired flag. The other control
lies on a different root, so its new graft never enters this fan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

attribute [local irreducible] blackBigonOneStripFanProgram blackBigonProjectedMarksProgram
  blackBigonStepGraftsProgram rootWordContainingPortProgram

end SymPlGH.Record
