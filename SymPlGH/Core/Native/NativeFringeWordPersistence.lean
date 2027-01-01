module

public import SymPlGH.Core.Native.NativeFringeReplayWordTape
public import SymPlGH.Core.Native.NativeFringeGroupedWordProgram

/-!
# Persistence of the indexed fringe word tables

A replay appends instructions and changes only the recorded left
occurrences. Grouping adds concatenations to the same table.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

private theorem fringeWordReplayPrefix_preserves (words : AddressedWord) (roots : List ℕ)
    (moves : List (ℕ × ℕ)) :
    let next := stateAfter fringeWordReplayStep.run (words,roots) moves
    words <+: next.1 ∧ next.2.length = roots.length ∧
      ∀ address, address ∉ moves.map Prod.fst → next.2[address]? = roots[address]? := by
  induction moves generalizing words roots with
  | nil => exact ⟨List.prefix_refl _,rfl,fun _ _ => rfl⟩
  | cons move remaining ih =>
    rcases move with ⟨left,right⟩
    let written := words ++ [(WordNode.dual (roots[right]?.getD 0) : WordNode ℕ ℕ).addressedRow,
      (WordNode.cat (roots[left]?.getD 0) (roots[right]?.getD 0) : WordNode ℕ ℕ).addressedRow,
      (WordNode.cat words.length (words.length+1) : WordNode ℕ ℕ).addressedRow]
    let directory := roots.set left (words.length+2)
    let next := stateAfter fringeWordReplayStep.run (written,directory) remaining
    obtain ⟨retained,count,unchanged⟩ := ih written directory
    have step := fringeWordReplayStep_run words roots left right
    change fringeWordReplayStep.run ((words,roots),left,right) = (written,directory) at step
    have reached : stateAfter fringeWordReplayStep.run (words,roots) ((left,right) :: remaining) = next := by
      change stateAfter fringeWordReplayStep.run (fringeWordReplayStep.run ((words,roots),left,right)) remaining = next
      rw [step]
    dsimp only
    rw [reached]
    refine ⟨(List.prefix_append _ _).trans retained,count.trans List.length_set,?_⟩
    intro address outside
    simp only [List.map_cons,List.mem_cons,not_or] at outside
    exact (unchanged address outside.2).trans (List.getElem?_set_ne (Ne.symm outside.1))

/-- The costed replay retains each old instruction at its original
address. An occurrence's word binding changes only if the tape lists
it as a left input. -/
theorem WordDag.fringeWordReplayTape_preserves {n : ℕ} (d : WordDag ℕ n) (roots : List ℕ)
    (fit : ∀ a ∈ roots, a < n) (moves : List (ℕ × ℕ))
    (present : ∀ move ∈ moves, move.1 < roots.length ∧ move.2 < roots.length) :
    let next := fringeWordReplayTapeProgram.run ((d.addressedWord,roots),moves)
    d.addressedWord <+: next.1 ∧ next.2.length = roots.length ∧
      ∀ address, address ∉ moves.map Prod.fst → next.2[address]? = roots[address]? := by
  intro next
  have output := d.fringeWordReplayTapeProgram_exact roots fit moves present
  change d.addressedWord <+: next.1 ∧ next.2.length = roots.length ∧
    ∀ address, address ∉ moves.map Prod.fst → next.2[address]? = roots[address]?
  dsimp only [next]
  rw [output]
  exact fringeWordReplayPrefix_preserves d.addressedWord roots moves

/-- The concatenations of one grouped root are appended after
all the original encoded instructions. -/
theorem WordDag.groupedRoot_addressedWord_prefix {n : ℕ} (d : WordDag ℕ n) (empty : Fin n)
    (roots : List (Fin n)) : d.addressedWord <+: (d.groupedRoot empty roots).1.dag.addressedWord := by
  induction roots with
  | nil => exact List.prefix_refl _
  | cons member rest ih =>
    simp only [groupedRoot,Extension.push,addressedWord_push]
    exact ih.trans (List.prefix_append _ _)

end SymPlGH.NativeOwner
