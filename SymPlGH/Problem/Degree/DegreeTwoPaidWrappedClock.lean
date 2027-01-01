module

public import SymPlGH.Problem.Degree.DegreeTwoPaidWrappedReplay
public import SymPlGH.Problem.Degree.DegreeTwoWrappedClock
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds

/-!
# Numbered successor of the paid two-endpoint replay

Both endpoint lists keep the original aliases. The saved word uses
their extended address table and refreshed decoder paths. Its new
owner is read in the same pair of numbered archive banks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.TwoSorted SymPlGH.Record.ProjectedHostCornerContext

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoPaidWrappedReplayProgram degreeTwoOpenedFanFoldProgram degreeTwoWrappedArcsProgram

end SymPlGH.Record
