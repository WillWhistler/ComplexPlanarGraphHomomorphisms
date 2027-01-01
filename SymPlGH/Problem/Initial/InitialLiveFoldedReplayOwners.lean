module

public import SymPlGH.Problem.Initial.InitialLiveOwnerIndex
public import SymPlGH.Problem.Live.LiveFoldedReplayOwners

/-!
# Initialise the persistent owners on the emitted entrance
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeSourceOneRoster

variable {l r : ℕ} (P : Presentation l r)

abbrev Raw_initialLiveFoldedReplayOwners := entranceSquarePaidQueryInputBits P
abbrev Marks_initialLiveFoldedReplayOwners := listBitEncoding foldedOwnerVacuumRowBits
abbrev Input_initialLiveFoldedReplayOwners := prodBitEncoding (Raw_initialLiveFoldedReplayOwners P) Marks_initialLiveFoldedReplayOwners
abbrev CupRows := listBitEncoding (optionBitEncoding foldedSubdivisionCupWordsBits)

/-- The paid directory gives the original live rows and the first
available cup key. Its original coefficient handles use the same sites. -/
def initialLiveFoldedReplayOwnersProgram :
    Program (EntranceSquarePaidQueryInput P × List FoldedOwnerVacuumRow) LiveFoldedReplayOwners
      (Input_initialLiveFoldedReplayOwners P) liveFoldedReplayOwnersBits := by
  let marks := projectSecond (Raw_initialLiveFoldedReplayOwners P) Marks_initialLiveFoldedReplayOwners
  let live := (initialFoldedOwnerRecipeStoreProgram P).fanout marks
  let index := (initialLiveOwnerIndexProgram P).comp (projectFirst (Raw_initialLiveFoldedReplayOwners P) Marks_initialLiveFoldedReplayOwners)
  let limit := (lengthFramedList foldedOwnerVacuumRowBits).comp marks
  let catalogue := limit.fanout (constant (Input_initialLiveFoldedReplayOwners P) CupRows [])
  exact live.fanout (index.fanout catalogue)

end SymPlGH.Record
