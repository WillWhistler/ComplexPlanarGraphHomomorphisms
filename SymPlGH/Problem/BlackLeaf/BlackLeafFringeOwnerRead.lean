module

public import SymPlGH.Problem.BlackLeaf.BlackLeafHostGroupMembers
public import SymPlGH.Problem.BlackLeaf.BlackLeafOwnerSlotCheck
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# Use the original fringe names to select the old host owners

A fringe name selects a placed owner on the old seam. Its paid word
must be the word emitted for that same fringe. The ordered group is
read only when every one of its owners is older.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackLeafFringeOwnerRead := natBitEncoding
private abbrev B := boolBitEncoding
abbrev BlackLeafFringeOwnerRead.Slot := blackLeafRecordSlotBits
open BlackLeafFringeOwnerRead
abbrev MaybeSlot := optionBitEncoding Slot
abbrev BlackLeafFringeOwnerRead.Directory := listBitEncoding MaybeSlot
abbrev Pair_blackLeafFringeOwnerRead := prodBitEncoding N_blackLeafFringeOwnerRead N_blackLeafFringeOwnerRead
abbrev BlackLeafFringeOwnerRead.Scope := prodBitEncoding (listBitEncoding N_blackLeafFringeOwnerRead) (listBitEncoding N_blackLeafFringeOwnerRead)
abbrev Context_blackLeafFringeOwnerRead := prodBitEncoding Directory N_blackLeafFringeOwnerRead
abbrev Member := prodBitEncoding Context_blackLeafFringeOwnerRead Pair_blackLeafFringeOwnerRead
abbrev BlackLeafFringeOwnerRead.Members := prodBitEncoding Context_blackLeafFringeOwnerRead (listBitEncoding Pair_blackLeafFringeOwnerRead)
abbrev BlackLeafFringeOwnerRead.Placed := listBitEncoding Slot

/-- Each entry belongs to an original fringe occurrence. It names
the occurrence's whole paid word, older owner, and physical scope. -/
abbrev BlackLeafFringeOwnerDirectory := List (Option BlackLeafRecordSlot)

/-- Only the exact word of the selected occurrence can be used as
an older owner. The bound is the old owner array's size. -/
def blackLeafFringeOwnerProgram :
    Program ((BlackLeafFringeOwnerDirectory × ℕ) × (ℕ × ℕ)) (Option BlackLeafRecordSlot) Member MaybeSlot := by
  let context := projectFirst Context_blackLeafFringeOwnerRead Pair_blackLeafFringeOwnerRead
  let member := projectSecond Context_blackLeafFringeOwnerRead Pair_blackLeafFringeOwnerRead
  let directory := (projectFirst Directory N_blackLeafFringeOwnerRead).comp context
  let bound := (projectSecond Directory N_blackLeafFringeOwnerRead).comp context
  let name := (projectFirst N_blackLeafFringeOwnerRead N_blackLeafFringeOwnerRead).comp member
  let address := (projectSecond N_blackLeafFringeOwnerRead N_blackLeafFringeOwnerRead).comp member
  let read := (selectFramedListGetD MaybeSlot none).comp (name.fanout directory)
  let base := (optionGetD Slot (0,0,([],[]))).comp read
  let word := (projectFirst N_blackLeafFringeOwnerRead (prodBitEncoding N_blackLeafFringeOwnerRead Scope)).comp base
  let owner := (projectFirst N_blackLeafFringeOwnerRead Scope).comp ((projectSecond N_blackLeafFringeOwnerRead (prodBitEncoding N_blackLeafFringeOwnerRead Scope)).comp base)
  let same := equal.comp (word.fanout address)
  let older := lessThan.comp (owner.fanout bound)
  let allowed := andBoolProgram.comp (same.fanout older)
  exact (selectByBool MaybeSlot).comp (allowed.fanout (read.fanout (constant Member MaybeSlot none)))

/-- The ordered read is absent when an original occurrence
has no matching older owner. -/
def blackLeafFringeOwnersProgram :
    Program ((BlackLeafFringeOwnerDirectory × ℕ) × List (ℕ × ℕ)) (Option (List BlackLeafRecordSlot))
      Members (optionBitEncoding Placed) := by
  let matched := retainedWordRow blackLeafFringeOwnerProgram
  let present := (mapFramedList (optionIsSome Slot)).comp matched
  let all := allBoolFramedListProgram.comp present
  let older := (compactOptionFramedList Slot (0,0,([],[]))).comp matched
  let result := (optionSome Placed).comp older
  exact (selectByBool (optionBitEncoding Placed)).comp
    (all.fanout (result.fanout (constant Members (optionBitEncoding Placed) none)))

abbrev BlackLeafFringeOwnerRead.AtStep := prodBitEncoding fieldedCheckerboardStepBits blackBigonStackSortedOutputBits

/-- Use the actual retiring mark to read the old owners on the
same selected shore in the grouped runtime. -/
def blackLeafFringeOwnersAtStepProgram :
    Program ((BlackLeafFringeOwnerDirectory × ℕ) × (FieldedCheckerboardStep × BlackBigonStackSortedOutput))
      (Option (List BlackLeafRecordSlot)) (prodBitEncoding Context_blackLeafFringeOwnerRead AtStep) (optionBitEncoding Placed) :=
  blackLeafFringeOwnersProgram.comp
    ((projectFirst Context_blackLeafFringeOwnerRead AtStep).fanout (blackLeafHostGroupMembersAtStepProgram.comp (projectSecond Context_blackLeafFringeOwnerRead AtStep)))

end SymPlGH.Record
