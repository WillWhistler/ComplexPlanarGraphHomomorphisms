module

public import SymPlGH.Problem.Terminal.TerminalFoldedRecipeRead
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeEarlierRefs

/-!
# Keep the earlier references of both kinds of saved region cells
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Retain the local slots in order, including all open cells before
the closed cells. The cup words and detached roots live on another tape. -/
def FoldedOwnerRecipeEntry.coefficientReferences : FoldedOwnerRecipeEntry → List ℕ
  | .inl _ => []
  | .inr (.inl row) => row.2.2.1
  | .inr (.inr (.inl row)) => (row.2.1.2.1 ++ row.2.1.2.2.1).flatMap (fun cell => cell.2.2)
  | .inr (.inr (.inr _)) => []

abbrev N_terminalFoldedRecipeReferences := natBitEncoding
abbrev TerminalFoldedRecipeReferences.Addresses := listBitEncoding N_terminalFoldedRecipeReferences
open TerminalFoldedRecipeReferences
abbrev Entry_terminalFoldedRecipeReferences := foldedOwnerRecipeEntryBits
abbrev Region := foldedRegionOwnerRecipeRowBits
abbrev TerminalFoldedRecipeReferences.Component := foldedRegionRecipeComponentBits
abbrev TerminalFoldedRecipeReferences.Components := listBitEncoding Component
abbrev TerminalFoldedRecipeReferences.Edits := ((PlanarHom.Complexity.BitEncoding.nat.prod
  (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat.list)).list).toFinEncoding

def regionCoefficientReferencesProgram : Program FoldedRegionOwnerRecipeRow (List ℕ) Region Addresses := by
  let receipt := optionBitEncoding checkerboardReplayOpenFoldReceiptBits
  let shared := foldedRegionSharedBodyBits
  let roster := listBitEncoding foldedVacuumSourceBits
  let sources := prodBitEncoding foldedOwnerVacuumRowBits (prodBitEncoding roster roster)
  let after := projectSecond receipt (prodBitEncoding foldedRegionRecipeBodyBits sources)
  let body := (projectFirst foldedRegionRecipeBodyBits sources).comp after
  let cells := (projectSecond shared (prodBitEncoding Components (prodBitEncoding Components Edits))).comp body
  let openCells := (projectFirst Components (prodBitEncoding Components Edits)).comp cells
  let closed := (projectFirst Components Edits).comp
    ((projectSecond Components (prodBitEncoding Components Edits)).comp cells)
  let joined := (appendFramedList Component).comp (openCells.fanout closed)
  let read := (projectSecond Edits Addresses).comp (projectSecond foldedRegionComponentRootBits (prodBitEncoding Edits Addresses))
  exact (flattenFramedList N_terminalFoldedRecipeReferences).comp ((mapFramedList read).comp joined)

private theorem regionCoefficientReferencesProgram_run (row : FoldedRegionOwnerRecipeRow) :
    regionCoefficientReferencesProgram.run row = (row.2.1.2.1 ++ row.2.1.2.2.1).flatMap (fun cell => cell.2.2) := by
  simp only [regionCoefficientReferencesProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,appendFramedList_run,mapFramedList_run,flattenFramedList_run,List.flatMap]
  rfl

/-- The polynomial-time program sending `row` to `row.coefficientReferences`. -/
def terminalFoldedCoefficientReferencesProgram : Program FoldedOwnerRecipeEntry (List ℕ) Entry_terminalFoldedRecipeReferences Addresses := by
  let roster := listBitEncoding foldedVacuumSourceBits
  let sources := prodBitEncoding foldedOwnerVacuumRowBits (prodBitEncoding roster roster)
  let after := projectSecond checkerboardReplayOpenFoldReceiptBits
    (prodBitEncoding foldedOwnerRecipeBodyBits (prodBitEncoding Addresses sources))
  let bound := (projectFirst Addresses sources).comp
    ((projectSecond foldedOwnerRecipeBodyBits (prodBitEncoding Addresses sources)).comp after)
  exact twoWaySumProgram (constant N_terminalFoldedRecipeReferences Addresses []) (twoWaySumProgram bound
    (twoWaySumProgram regionCoefficientReferencesProgram (constant detachedOwnerRecipeRowBits Addresses [])))

/-- The coefficient references program lists the coefficient references of a recipe row. -/
theorem terminalFoldedCoefficientReferencesProgram_run (row : FoldedOwnerRecipeEntry) :
    terminalFoldedCoefficientReferencesProgram.run row = row.coefficientReferences := by
  rcases row with _ | (_ | (_ | _))
  all_goals simp only [terminalFoldedCoefficientReferencesProgram,FoldedOwnerRecipeEntry.coefficientReferences,
    twoWaySumProgram_run_inl,twoWaySumProgram_run_inr,constant_run,regionCoefficientReferencesProgram_run,
    Program.comp_run,projectFirst_run,projectSecond_run]

/-- The chronological replay invariant applies to every printed
component reference. The source archive retains its own numbering. -/
theorem FoldedOwnerRecipeStore.HasEarlierReferences.coefficient_refs {store : FoldedOwnerRecipeStore}
    (earlier : store.HasEarlierReferences) {i : ℕ} {row : FoldedOwnerRecipeEntry}
    (printed : store.1[i]? = some row) {child : ℕ} (used : child ∈ row.coefficientReferences) :
    child < i := by
  have atRow := earlier.1 i row printed
  rcases row with _ | (_ | (_ | _))
  · exact (List.not_mem_nil used).elim
  · exact atRow child used
  · rename_i region
    change child ∈ (region.2.1.2.1 ++ region.2.1.2.2.1).flatMap (fun cell => cell.2.2) at used
    obtain ⟨component,saved,found⟩ := List.mem_flatMap.mp used
    rcases List.mem_append.mp saved with opened | closed
    · exact atRow.1 component opened child found
    · exact atRow.2 component closed child found
  · exact (List.not_mem_nil used).elim

end SymPlGH.Record
