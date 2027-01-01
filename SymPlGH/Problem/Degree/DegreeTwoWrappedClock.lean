module

public import SymPlGH.Problem.Degree.DegreeTwoWrappedReplayRead

/-!
# Successor of the numbered wrapped degree-two replay

The new passage binds the word made with the two opened controls.
The surviving face begins at the original following flag, and the
census pairs the updated live rows with the new passage catalogue.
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
  degreeTwoWrappedReplayProgram degreeTwoWrappedArcsProgram

end SymPlGH.Record
