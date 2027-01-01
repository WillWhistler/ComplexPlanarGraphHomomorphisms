module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanRootPorts
public import SymPlGH.Problem.BlackBigon.BlackBigonFanNonempty

/-!
# Keep the new decoder on an actual surviving dark flag

Both original shores have a surviving dark contact. Its based
layout uses the newly numbered decoder from that same old root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev graph (x : Input R) := x.val.val.graph
private abbrev source (x : Input R) := publicBlockFaceMap (graph R x)
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  rootWordContainingPortProgram blackBigonStepGraftsProgram

end SymPlGH.Record
