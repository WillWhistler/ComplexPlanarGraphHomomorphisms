module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalCut
public import SymPlGH.Problem.Initial.InitialDegreeTwoRootRoster

/-!
# The original entrance reads the first actual checkerboard clock
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev trace (x : FieldedEvenEdgefulInput R) := (fieldedEvenCheckerboardTraceProgram R).run x
private abbrev map (x : FieldedEvenEdgefulInput R) := publicBlockFaceMap x.val.val.graph

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram fieldedEvenCheckerboardScheduleProgram
  fieldedInitialCheckerboardStepProgram fieldedEvenCheckerboardStepProgram

end SymPlGH.Record
