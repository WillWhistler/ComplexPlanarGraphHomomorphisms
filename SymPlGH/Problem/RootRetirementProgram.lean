module

public import SymPlGH.Problem.Live.LiveRootContourOrbit
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import SymPlGH.Source.Permutation.PermutationSelectedCyclicRow
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Retire original root flags and install paid fringes

The edit reads old flag numbers even when the live map has been
renumbered. An attached fringe replaces its own retired socket.
Other slots stay in their previous order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_rootRetirementProgram := natBitEncoding
abbrev Pair_rootRetirementProgram := prodBitEncoding N_rootRetirementProgram N_rootRetirementProgram
abbrev RootRetirementProgram.Names := listBitEncoding N_rootRetirementProgram
open RootRetirementProgram
abbrev RootRetirementProgram.Grafts := listBitEncoding Pair_rootRetirementProgram
abbrev RootRetirementProgram.Slot := physicalRootPortBits
abbrev Row_rootRetirementProgram := listBitEncoding Slot
abbrev Rows_rootRetirementProgram := listBitEncoding Row_rootRetirementProgram

/-- The bit encoding of pairs of `Names` and `Grafts`. -/
abbrev rootRetirementBits := prodBitEncoding Names Grafts

/-- A graft names the old hole and the new paid fringe occurrence. -/
def rootRetiredSlot (retired : List ℕ) (grafts : List (ℕ × ℕ)) (slot : DecoratedRootSlot) :
    List DecoratedRootSlot :=
  if slot.1 || !decide (slot.2 ∈ retired) then [slot]
  else (grafts[((grafts.map Prod.fst).idxOf slot.2)]?).toList.map fun graft => (true,graft.2)

def rootRetiredSlotProgram :
    Program ((List ℕ × List (ℕ × ℕ)) × DecoratedRootSlot) (List DecoratedRootSlot)
      (prodBitEncoding rootRetirementBits Slot) Row_rootRetirementProgram := by
  let input := prodBitEncoding rootRetirementBits Slot
  let edit := projectFirst rootRetirementBits Slot
  let slot := projectSecond rootRetirementBits Slot
  let key := (projectSecond boolBitEncoding N_rootRetirementProgram).comp slot
  let retired := (projectFirst Names Grafts).comp edit
  let grafts := (projectSecond Names Grafts).comp edit
  let deco := (projectFirst boolBitEncoding N_rootRetirementProgram).comp slot
  let inRetired := lessThan.comp (((firstIndexFramedList N_rootRetirementProgram).comp (key.fanout retired)).fanout
    ((lengthFramedList N_rootRetirementProgram).comp retired))
  let keep := orBoolProgram.comp (deco.fanout ((ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp inRetired))
  let names := (mapFramedList (projectFirst N_rootRetirementProgram N_rootRetirementProgram)).comp grafts
  let atGraft := (firstIndexFramedList N_rootRetirementProgram).comp (key.fanout names)
  let hit := (selectOptionalFramedList Pair_rootRetirementProgram).comp (atGraft.fanout grafts)
  let paid := (constant Pair_rootRetirementProgram boolBitEncoding true).fanout (projectSecond N_rootRetirementProgram N_rootRetirementProgram)
  let newSlot := (mapFramedList paid).comp ((optionToFramedList Pair_rootRetirementProgram (0,0)).comp hit)
  exact (selectByBool Row_rootRetirementProgram).comp
    (keep.fanout (((singletonFramedList Slot).comp slot).fanout newSlot))

/-- Fill the retired sockets on every old row. The algorithm
copies unchanged root and fringe slots with their original names. -/
def rootRetirementProgram :
    Program ((List ℕ × List (ℕ × ℕ)) × List (List DecoratedRootSlot))
      (List (List DecoratedRootSlot)) (prodBitEncoding rootRetirementBits Rows_rootRetirementProgram) Rows_rootRetirementProgram :=
  retainedWordRow ((flattenFramedList Slot).comp (retainedWordRow rootRetiredSlotProgram))

end SymPlGH.Record
