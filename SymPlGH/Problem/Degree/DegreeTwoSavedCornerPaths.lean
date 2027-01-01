module

public import SymPlGH.Problem.Degree.DegreeTwoSavedCornerReplay
public import SymPlGH.Problem.Degree.DegreeTwoCornerStripPacket

/-!
# Read the paid corner paths at the original mixed COPY visits

Each selected original corner acquires one numbered passage with
the saved word's two consecutive coordinates on the mixed fan.
The previous strip addresses and inputs keep their typed meaning.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.TwoSorted

section Numbering

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoSavedCornerFanProgram degreeTwoStepAnchorProgram degreeTwoDecoratedVisitsProgram

end Numbering

end SymPlGH.Record
