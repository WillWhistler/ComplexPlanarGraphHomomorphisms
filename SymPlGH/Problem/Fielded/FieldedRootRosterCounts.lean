module

public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootCounts
public import SymPlGH.Problem.Chronological.ChronologicalRootRetirementCounts
public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay

/-!
# Count slots in each chronological root move

The black grafts and the nonterminal folded graft replace existing
slots. The other moves only redistribute or erase slots. The
name provenance identifies exactly which writer can supply a new name.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_fieldedRootRosterCounts := natBitEncoding
abbrev FieldedRootRosterCounts.Tick := prodBitEncoding rootRosterBits fieldedCheckerboardStepBits
open FieldedRootRosterCounts
abbrev FieldedRootRosterCounts.Grafts := listBitEncoding (prodBitEncoding N_fieldedRootRosterCounts N_fieldedRootRosterCounts)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

variable (blackBigon : Program (RootRoster × FieldedCheckerboardStep) (List (ℕ × ℕ)) Tick Grafts)
  (blackLeaf foldedWhite : Program (RootRoster × FieldedCheckerboardStep) ℕ Tick N_fieldedRootRosterCounts)

end SymPlGH.Record
