module

public import SymPlGH.Problem.Degree.DegreeTwoSavedCornerPaths
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootSuccessor

/-!
# Read the paid root and corner directories at the next M2 clock

The paid M2 result carries its own updated corner and decoder paths.
The successor chart uses the same fused contour as the numbered
graph contraction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoPaidRootReplayProgram degreeTwoPaidWrappedReplayProgram degreeTwoStepRootRosterProgram
  degreeTwoSavedCornerReplayProgram degreeTwoSavedCornerFanProgram

end SymPlGH.Record
