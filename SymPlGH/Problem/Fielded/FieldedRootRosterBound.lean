module

public import SymPlGH.Problem.Fielded.FieldedRootRosterCounts
public import SymPlGH.Problem.DecoratedRootEncodingBound

/-!
# Bound every prefix of the chronological root replay

Root slots are charged to the entrance. The length of the fringe
directory grows only when the selected move allocates a new address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_fieldedRootRosterBound := natBitEncoding
abbrev FieldedRootRosterBound.Tick := prodBitEncoding rootRosterBits fieldedCheckerboardStepBits
open FieldedRootRosterBound
abbrev FieldedRootRosterBound.Grafts := listBitEncoding (prodBitEncoding N_fieldedRootRosterBound N_fieldedRootRosterBound)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
variable (blackBigon : Program (RootRoster × FieldedCheckerboardStep) (List (ℕ × ℕ)) Tick Grafts)
  (blackLeaf foldedWhite : Program (RootRoster × FieldedCheckerboardStep) ℕ Tick N_fieldedRootRosterBound)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x
private abbrev rootMove := fieldedCheckerboardRootMoveProgram blackBigon blackLeaf foldedWhite

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
