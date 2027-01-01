module

public import SymPlGH.Problem.Degree.DegreeTwoCyclicBareWrite
public import SymPlGH.Problem.Degree.DegreeTwoProjectedFaceSuccessor

/-!
# Read the successor of the cyclic degree-two writer

The replacement begins at the original following flag.
Everything after that flag is the measured exterior of the cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoCyclicBareWriteProgram degreeTwoSelectedProjectedBareArcsProgram

end SymPlGH.Record
