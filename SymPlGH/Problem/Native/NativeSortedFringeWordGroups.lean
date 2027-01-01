module

public import SymPlGH.Problem.Native.NativeBothFringeGroupRoots

/-!
# Replay and group on the same original word table

Both groups start at the original empty root, carried through
every interchange by its original numeral. The two resulting
roots decode to the literal paid signed cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted.MarkedOwnerCut

abbrev N_nativeSortedFringeWordGroups := natBitEncoding
abbrev NativeSortedFringeWordGroups.Names := listBitEncoding N_nativeSortedFringeWordGroups
open NativeSortedFringeWordGroups
abbrev NativeSortedFringeWordGroups.Groups := prodBitEncoding Names Names
abbrev NativeSortedFringeWordGroups.Moves := listBitEncoding (prodBitEncoding N_nativeSortedFringeWordGroups N_nativeSortedFringeWordGroups)
abbrev Data_nativeSortedFringeWordGroups := prodBitEncoding Names fringeSortStateBits
/-- The bit encoding of pairs of `groupedWordStateBits` and `Data`. -/
abbrev sortedFringeWordGroupsInputBits := prodBitEncoding groupedWordStateBits Data_nativeSortedFringeWordGroups
/-- The bit encoding of pairs of `bothFringeGroupRootsOutputBits` and `Names`. -/
abbrev sortedFringeGroupedStateBits := prodBitEncoding bothFringeGroupRootsOutputBits Names

/-- Replay the printed tape and append the printed groups,
using the same directory and original empty root. The output
keeps the current occurrence bindings. -/
def sortedFringeGroupedStateProgram :
    Program (GroupedWordState × (List ℕ × FringeSortState)) ((AddressedWord × (ℕ × ℕ)) × List ℕ)
      sortedFringeWordGroupsInputBits sortedFringeGroupedStateBits := by
  let state := projectFirst groupedWordStateBits Data_nativeSortedFringeWordGroups
  let data := projectSecond groupedWordStateBits Data_nativeSortedFringeWordGroups
  let dir := (projectFirst Names fringeSortStateBits).comp data
  let printed := (projectSecond Names fringeSortStateBits).comp data
  let words := (projectFirst addressedWordBits N_nativeSortedFringeWordGroups).comp state
  let empty := (projectSecond addressedWordBits N_nativeSortedFringeWordGroups).comp state
  let tape := (projectSecond Groups Moves).comp printed
  let groups := (projectFirst Groups Moves).comp printed
  let update := fringeWordReplayTapeProgram.comp ((words.fanout dir).fanout tape)
  let updatedWords := (projectFirst addressedWordBits Names).comp update
  let updatedDir := (projectSecond addressedWordBits Names).comp update
  let query := (updatedWords.fanout empty).fanout (updatedDir.fanout groups)
  let bindings := (projectFirst Names Groups).comp (projectSecond groupedWordStateBits (prodBitEncoding Names Groups))
  exact (bothFringeGroupRootsProgram.fanout bindings).comp query

/-- The grouped state program replays and groups the sorted fringe words. -/
theorem sortedFringeGroupedStateProgram_run (state : GroupedWordState) (directory : List ℕ)
    (printed : FringeSortState) :
    let next := fringeWordReplayTapeProgram.run ((state.1,directory),printed.2)
    sortedFringeGroupedStateProgram.run (state,directory,printed) =
      (bothFringeGroupRootsProgram.run ((next.1,state.2),next.2,printed.1),next.2) := by
  simp only [sortedFringeGroupedStateProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : CheckerboardEncoderControl R false lc embed} {V : CheckerboardEncoderControl R true rc embed}

end SymPlGH.TwoSorted.NativeFringeEntry
