module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapWordPartition
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentCappedSequence
public import SymPlGH.Complexity.Structured.MalTsevIndexedPinCompressedProgram
public import SymPlGH.Complexity.Structured.MalTsevDropLastFrameProgram

/-!
# Pin and project the last coordinate of a paid frame

Move the label to the first position, apply the checked first pin,
and use the same transposition to restore the original order.
Dropping the last entry then keeps the original variables in order.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Complexity.Structured

noncomputable section

variable {d : ℕ}

local notation "A" => finBitEncoding d
local notation "R" => listBitEncoding (listBitEncoding A)
local notation "M" => listBitEncoding unitBitEncoding
local notation "S" => prodBitEncoding M R

def lastCoordinateSwapWordProgram : Program (List Unit) (List ℕ) M (listBitEncoding natBitEncoding) :=
  let count := lengthFramedList unitBitEncoding
  let last := subtract.comp (count.fanout (constant M natBitEncoding 1))
  selectedSwapWordProgram.comp ((Program.identity M).fanout last)

@[simp] theorem lastCoordinateSwapWordProgram_run (markers : List Unit) :
    lastCoordinateSwapWordProgram.run markers = selectedSwapWordProgram.run (markers,markers.length-1) := by
  simp [lastCoordinateSwapWordProgram]

/-- Extract a fibre at the last coordinate and forget that coordinate.
The marker word includes the designated coordinate. -/
def lastCoordinateFibreProgram (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program ((List Unit × List (List (Fin d))) × Fin d) (List (List (Fin d))) (prodBitEncoding S A) R := by
  let source := projectFirst S A
  let value := projectSecond S A
  let markers := (projectFirst M R).comp source
  let word := lastCoordinateSwapWordProgram.comp markers
  let swap := adjacentCompressedCappedSequenceProgram d fallback operation
  let moved := swap.comp (source.fanout word)
  let first := (constant (prodBitEncoding S A) natBitEncoding 0).fanout value
  let pinned := (malTsevIndexedPinCompressedProgram d fallback operation).comp (first.fanout moved)
  let restore := swap.comp ((markers.fanout pinned).fanout word)
  exact (malTsevDropLastFrameProgram d).comp ((projectSecond M R).comp restore)

private theorem pinnedSwapRelation_preserved {n : ℕ} (operation : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev operation) (relation : (Fin (n+1) → Fin d) → Prop)
    (preserves : PreservesRelation operation relation) (first last : Fin (n+1)) (tag : Fin d) :
    PreservesRelation operation (fun tuple => SwappedRelation relation first last tuple ∧ tuple first = tag) := by
  intro a b c ha hb hc
  refine ⟨swappedRelation_preserved operation relation preserves first last _ _ _ ha.1 hb.1 hc.1,?_⟩
  change operation (a first) (b first) (c first) = tag
  rw [ha.2,hb.2,hc.2,malTsev.1]

/-- The result gives a correctly ordered common-prefix frame for the
exact last-coordinate fibre. Empty and nullary projected relations
are allowed. -/
theorem lastCoordinateFibreProgram_exact {n : ℕ}
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev operation) (relation : (Fin (n+1) → Fin d) → Prop)
    (preserves : PreservesRelation operation relation)
    (markers : List Unit) (rows : List (List (Fin d))) (width : markers.length = n+1)
    (rowsWidth : ∀ row ∈ rows, row.length = n+1)
    (frame : MalTsevFrame relation (fun tuple => List.ofFn tuple ∈ rows))
    (tag : Fin d) :
    let output := (lastCoordinateFibreProgram fallback operation).run ((markers,rows),tag)
    (∀ row ∈ output, row.length = n) ∧
      MalTsevFrame (lastCoordinateProjection (fun tuple => relation tuple ∧ tuple (Fin.last n) = tag))
        (fun tuple => List.ofFn tuple ∈ output) := by
  let first : Fin (n+1) := 0
  let last := Fin.last n
  let positions := selectedSwapWordPositions n last
  let word := positions.map fun pair => pair.1.val
  let swap := adjacentCompressedCappedSequenceProgram d fallback operation
  have wordRead : lastCoordinateSwapWordProgram.run markers = word := by
    rw [lastCoordinateSwapWordProgram_run, width, Nat.add_sub_cancel]
    exact selectedSwapWordProgram_run_valid n markers width last
  let moved := swap.run ((markers,rows),word)
  have movedFacts := adjacentCompressedCappedSequenceProgram_frame fallback operation malTsev
    relation preserves markers width rows rowsWidth frame positions (selectedSwapWordPositions_valid n last)
  have swapRelation (s : (Fin (n+1) → Fin d) → Prop) :
      AdjacentSwapRelationSequence s positions = SwappedRelation s first last :=
    selectedSwapWordPositionsPositive_relation_eq_swap (Nat.zero_lt_succ n) last s
  have readMarkers : moved.1 = markers := movedFacts.1
  have movedFrame : MalTsevFrame (SwappedRelation relation first last) (fun tuple => List.ofFn tuple ∈ moved.2) := by
    rw [← swapRelation]
    exact movedFacts.2.1
  have movedPreserves := swappedRelation_preserved operation relation preserves first last
  let pinned := (malTsevIndexedPinCompressedProgram d fallback operation).run ((0,tag),(markers,moved.2))
  let pinnedRelation := fun tuple => SwappedRelation relation first last tuple ∧ tuple first = tag
  have pinnedFrame : MalTsevFrame pinnedRelation (fun tuple => List.ofFn tuple ∈ pinned) :=
    malTsevIndexedPinCompressedProgram_isFrame fallback operation malTsev _ movedPreserves
      moved.2 movedFacts.2.2.1 movedFrame markers width first tag
      (fun _ _ _ _ _ prior => (Nat.not_lt_zero _ prior).elim)
  have pinnedWidth : ∀ row ∈ pinned, row.length = n+1 := by
    intro row live
    exact (malTsevIndexedPinCompressedProgram_row_length fallback operation 0 tag markers moved.2 row live).trans width
  let restored := (swap.run ((markers,pinned),word)).2
  have restoredFacts := adjacentCompressedCappedSequenceProgram_frame fallback operation malTsev
    pinnedRelation (pinnedSwapRelation_preserved operation malTsev relation preserves first last tag)
    markers width pinned pinnedWidth pinnedFrame positions (selectedSwapWordPositions_valid n last)
  have restoredRelation :
      AdjacentSwapRelationSequence pinnedRelation positions =
        (fun tuple => relation tuple ∧ tuple last = tag) := by
    rw [swapRelation]
    funext tuple
    simp [pinnedRelation,SwappedRelation]
  have kept : MalTsevFrame (fun tuple => relation tuple ∧ tuple last = tag)
      (fun tuple => List.ofFn tuple ∈ restored) := by
    rw [← restoredRelation]
    exact restoredFacts.2.1
  have outputRead : (lastCoordinateFibreProgram fallback operation).run ((markers,rows),tag) =
      (malTsevDropLastFrameProgram d).run restored := by
    simp only [lastCoordinateFibreProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, constant_run, wordRead]
    change (malTsevDropLastFrameProgram d).run
      (swap.run ((markers,(malTsevIndexedPinCompressedProgram d fallback operation).run ((0,tag),moved)),word)).2 = _
    rw [show moved = (markers,moved.2) from Prod.ext readMarkers rfl]
  intro output
  have exactOutput : output = (malTsevDropLastFrameProgram d).run restored := outputRead
  rw [exactOutput]
  refine ⟨?_,malTsevDropLastFrameProgram_isFrame_of_raw fallback _ restored restoredFacts.2.2.1 kept⟩
  simp only [malTsevDropLastFrameProgram_run]
  intro row live
  obtain ⟨source,sourceLive,rfl⟩ := List.mem_map.mp live
  rw [List.length_dropLast,restoredFacts.2.2.1 _ sourceLive]
  omega

end
end SymPlGH.Problem.CaiChen
