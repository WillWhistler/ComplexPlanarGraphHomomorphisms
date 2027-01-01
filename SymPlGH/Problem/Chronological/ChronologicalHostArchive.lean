module

public import SymPlGH.Problem.ArchiveDegreeTwoReplay

/-!
# Read the selected archived centre in original coordinates

Removing saved product slots from the old contour preserves the
original incidence cycle. Its three consecutive printed corners
identify the unique centre in the archived interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot

/-- Extract only the original incidence labels, retaining their order. -/
def boundHostCorners (word : List BoundHostSlot) : List CheckerboardSocketPair :=
  word.filterMap fun slot => slot.getLeft?

/-- A site is a corner of a host word exactly when some slot of the word has it as its corner. -/
@[simp]
theorem mem_boundHostCorners {word : List BoundHostSlot} {site : CheckerboardSocketPair} :
    site ∈ boundHostCorners word ↔ corner site ∈ word := by
  simp only [boundHostCorners,List.mem_filterMap]
  constructor
  · intro ⟨slot,member,read⟩
    cases slot <;> simp_all
  · intro member
    exact ⟨corner site,member,rfl⟩

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepAnchorProgram degreeTwoStepFollowingHostProgram degreeTwoStepRootCutsProgram
  degreeTwoStepRootRosterProgram degreeTwoSelectedHostRecipeProgram

end SymPlGH.Record
