module

public import SymPlGH.Problem.Native.NativeGroupedFringeWordBinding
public import SymPlGH.Problem.Native.NativeFringeReplayBindings

/-!
# Emit both native group roots from the same numbered replay

Both groups use the existing root directory. The second pass
extends the first table, keeping the first grouped root and
every original occurrence binding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted.MarkedOwnerCut

abbrev N_nativeBothFringeGroupRoots := natBitEncoding
abbrev NativeBothFringeGroupRoots.Names := listBitEncoding N_nativeBothFringeGroupRoots
open NativeBothFringeGroupRoots
abbrev Pair_nativeBothFringeGroupRoots := prodBitEncoding N_nativeBothFringeGroupRoots N_nativeBothFringeGroupRoots
abbrev NativeBothFringeGroupRoots.Groups := prodBitEncoding Names Names
abbrev Data_nativeBothFringeGroupRoots := prodBitEncoding Names Groups

/-- The bit encoding of pairs of `groupedWordStateBits` and `Data`. -/
abbrev bothFringeGroupRootsInputBits := prodBitEncoding groupedWordStateBits Data_nativeBothFringeGroupRoots
/-- The bit encoding of pairs of `addressedWordBits` and `Pair`. -/
abbrev bothFringeGroupRootsOutputBits := prodBitEncoding addressedWordBits Pair_nativeBothFringeGroupRoots

/-- Append both selected groups, using the same original empty
root, and retain their two exact new word addresses. -/
def bothFringeGroupRootsProgram :
    Program (GroupedWordState × (List ℕ × (List ℕ × List ℕ))) (AddressedWord × (ℕ × ℕ))
      bothFringeGroupRootsInputBits bothFringeGroupRootsOutputBits := by
  let words := projectFirst groupedWordStateBits Data_nativeBothFringeGroupRoots
  let data := projectSecond groupedWordStateBits Data_nativeBothFringeGroupRoots
  let directory := (projectFirst Names Groups).comp data
  let rows := (projectSecond Names Groups).comp data
  let left := (projectFirst Names Names).comp rows
  let right := (projectSecond Names Names).comp rows
  let first := groupedFringeWordProgram.comp (words.fanout (directory.fanout left))
  let saved := (projectFirst addressedWordBits N_nativeBothFringeGroupRoots).comp first
  let empty := (projectSecond addressedWordBits N_nativeBothFringeGroupRoots).comp words
  let second := groupedFringeWordProgram.comp ((saved.fanout empty).fanout (directory.fanout right))
  let final := (projectFirst addressedWordBits N_nativeBothFringeGroupRoots).comp second
  let root := projectSecond addressedWordBits N_nativeBothFringeGroupRoots
  exact final.fanout ((root.comp first).fanout (root.comp second))

/-- The roots program emits both native fringe group roots. -/
theorem bothFringeGroupRootsProgram_run (words : GroupedWordState) (directory left right : List ℕ) :
    let first := groupedFringeWordProgram.run (words,directory,left)
    let second := groupedFringeWordProgram.run ((first.1,words.2),directory,right)
    bothFringeGroupRootsProgram.run (words,directory,left,right) = (second.1,first.2,second.2) := by
  simp only [bothFringeGroupRootsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

end SymPlGH.TwoSorted.NativeFringeEntry
