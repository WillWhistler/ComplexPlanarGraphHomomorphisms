module

public import SymPlGH.Problem.Native.NativeGroupedFringeRows
public import SymPlGH.Problem.Native.NativeFringeCutWord
public import SymPlGH.Core.Native.NativeFringeWordPersistence
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Read the grouped cut from the two original numeric tables

The selected occurrence row reads its live word bindings.
The compiler writes their concatenation once. On the paid
group its new root has exactly the original ordered ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_nativeGroupedFringeWordBinding := natBitEncoding
abbrev NativeGroupedFringeWordBinding.Names := listBitEncoding N_nativeGroupedFringeWordBinding
open NativeGroupedFringeWordBinding
abbrev IndexRow := prodBitEncoding Names Names
/-- The bit encoding of pairs of `groupedWordStateBits` and `IndexRow`. -/
abbrev groupedFringeWordInputBits := prodBitEncoding groupedWordStateBits IndexRow

def originalRootsProgram : Program (List ℕ × List ℕ) (List ℕ) IndexRow Names :=
  let name := projectSecond Names N_nativeGroupedFringeWordBinding
  let table := projectFirst Names N_nativeGroupedFringeWordBinding
  retainedWordRow ((selectFramedListGetD N_nativeGroupedFringeWordBinding 0).comp (name.fanout table))

private theorem originalRootsProgram_run (table row : List ℕ) :
    originalRootsProgram.run (table,row) = row.map (fun i => table[i]?.getD 0) := by
  simp only [originalRootsProgram,retainedWordRow_run,Program.comp_run,Program.fanout_run,
    selectFramedListGetD_run,projectFirst_run,projectSecond_run]

/-- Read the current root of each original occurrence and
write one grouped root from the exact selected shore row. -/
def groupedFringeWordProgram : Program (GroupedWordState × (List ℕ × List ℕ)) GroupedWordState
    groupedFringeWordInputBits groupedWordStateBits :=
  let state := projectFirst groupedWordStateBits IndexRow
  let row := originalRootsProgram.comp (projectSecond groupedWordStateBits IndexRow)
  groupedWordProgram.comp (state.fanout row)

/-- The grouped fringe word program runs the grouped word program on the row with each index
    replaced by its directory entry (0 when out of range). -/
theorem groupedFringeWordProgram_run (initial : GroupedWordState) (directory row : List ℕ) :
    groupedFringeWordProgram.run (initial,directory,row) =
      groupedWordProgram.run (initial,row.map (fun i => directory[i]?.getD 0)) := by
  simp only [groupedFringeWordProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    originalRootsProgram_run]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  {side : Bool} (host : CheckerboardEncoderControl R side (if side then rc else lc) embed)

local notation "Entry" => NativeFringeEntry sources one host

end SymPlGH.TwoSorted.NativeFringeEntry
