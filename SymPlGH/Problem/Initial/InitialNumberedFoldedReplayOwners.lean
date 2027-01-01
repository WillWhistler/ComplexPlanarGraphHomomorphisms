module

public import SymPlGH.Problem.Folded.FoldedLiveWindowPrepare
public import SymPlGH.Problem.Initial.InitialLiveFoldedReplayOwners

/-!
# Keep the original coefficient-graph numbering in the paid seed

The sparse index includes explicit vacuum source sites in the paid
atlas. The old coefficient graph enumerates the original owner
vertices, then the comparison vertices, with these stable names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeSourceOneRoster

abbrev N_initialNumberedFoldedReplayOwners := natBitEncoding
abbrev InitialNumberedFoldedReplayOwners.O := optionBitEncoding N_initialNumberedFoldedReplayOwners
open InitialNumberedFoldedReplayOwners
abbrev Rows_initialNumberedFoldedReplayOwners := listBitEncoding O
abbrev Sites_initialNumberedFoldedReplayOwners := listBitEncoding N_initialNumberedFoldedReplayOwners

def occupiedOwnerNameProgram :
    Program (Unit × (ℕ × Option ℕ)) (Option ℕ)
      (prodBitEncoding unitBitEncoding (prodBitEncoding N_initialNumberedFoldedReplayOwners O)) O := by
  let input := prodBitEncoding unitBitEncoding (prodBitEncoding N_initialNumberedFoldedReplayOwners O)
  let row := projectSecond unitBitEncoding (prodBitEncoding N_initialNumberedFoldedReplayOwners O)
  let occupied := (optionIsSome N_initialNumberedFoldedReplayOwners).comp ((projectSecond N_initialNumberedFoldedReplayOwners O).comp row)
  let name := (optionSome N_initialNumberedFoldedReplayOwners).comp ((projectFirst N_initialNumberedFoldedReplayOwners O).comp row)
  exact (selectByBool O).comp (occupied.fanout (name.fanout (constant input O none)))

/-- Scan the occupied entries in the paid sparse coefficient index
and retain their stable physical addresses in order. -/
def occupiedOwnerNamesProgram : Program (List (Option ℕ)) (List ℕ) Rows_initialNumberedFoldedReplayOwners Sites_initialNumberedFoldedReplayOwners :=
  (compactOptionFramedList N_initialNumberedFoldedReplayOwners 0).comp ((indexedRetainedWordRow occupiedOwnerNameProgram).comp
    ((constant Rows_initialNumberedFoldedReplayOwners unitBitEncoding ()).fanout (Program.identity Rows_initialNumberedFoldedReplayOwners)))

variable {l r : ℕ} (P : Presentation l r)

abbrev Raw_initialNumberedFoldedReplayOwners := entranceSquarePaidQueryInputBits P
abbrev Marks_initialNumberedFoldedReplayOwners := listBitEncoding foldedOwnerVacuumRowBits
abbrev Input_initialNumberedFoldedReplayOwners := prodBitEncoding (Raw_initialNumberedFoldedReplayOwners P) Marks_initialNumberedFoldedReplayOwners

/-- The immutable book, source directory and dense site names are
all derived from the same measured paid entrance. -/
def initialNumberedFoldedReplayOwnersProgram :
    Program (EntranceSquarePaidQueryInput P × List FoldedOwnerVacuumRow) NumberedFoldedReplayOwners
      (Input_initialNumberedFoldedReplayOwners P) numberedFoldedReplayOwnersBits := by
  let seed := initialLiveFoldedReplayOwnersProgram P
  let index := (projectFirst Rows_initialNumberedFoldedReplayOwners (prodBitEncoding N_initialNumberedFoldedReplayOwners (listBitEncoding
      (optionBitEncoding foldedSubdivisionCupWordsBits)))).comp
    ((projectSecond liveFoldedOwnersBits liveFoldedCoefficientIndexBits).comp seed)
  exact seed.fanout (occupiedOwnerNamesProgram.comp index)

end SymPlGH.Record
