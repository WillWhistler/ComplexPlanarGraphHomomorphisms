module

public import SymPlGH.Problem.ArchiveDegreeTwoBounds

/-!
# Previous owners of saved host subtrees

A newly saved product refers to the old host occurrences it
absorbed. Their owners were allocated before it, and their
old input handles are read unchanged at those earlier rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The C-valued payloads in the actual saved order. -/
def selectedHostPredecessors (recipe : SelectedHostRecipe) : List HostPassageBinding :=
  recipe.2.filterMap (fun row => row.2.bind Sum.getRight?)

/-- Each installed C-valued occurrence still has the recipe
at its owner's original word. -/
def SelectedHostArchive.reads (archive : SelectedHostArchive) (storage : HostOccurrenceStorage) : Prop :=
  ∀ binding ∈ storage.2, ∃ recipe, archive[binding.1.1]? = some (binding.1.2,recipe)

variable {Name : Type} [BEq Name] [LawfulBEq Name] (encoding : BitEncoding Name)

attribute [local irreducible] degreeTwoStepArchivedReplayProgram degreeTwoStepBoundHostReplayProgram
  measuredHostIntervalProgram degreeTwoStepRootRosterProgram degreeTwoSelectedHostRecipeProgram

/-- A saved host recipe can only refer to earlier paid owners.
The physical child keeps its originally saved input word. -/
def SelectedHostArchive.PredecessorsRead (archive : SelectedHostArchive) : Prop :=
  ∀ i word recipe, archive[i]? = some (word,recipe) →
    ∀ binding ∈ selectedHostPredecessors recipe,
      binding.1.1 < i ∧ ∃ child, archive[binding.1.1]? = some (binding.1.2,child)

end SymPlGH.Record
