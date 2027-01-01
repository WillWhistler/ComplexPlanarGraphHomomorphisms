module

public import SymPlGH.Problem.Measured.MeasuredHostOccurrenceReplay
public import SymPlGH.Problem.Initial.InitialFringeDirectory

/-!
# Read the ordered host grammar

The original black host rows contain only their physical corners.
On later rows the lookup preserves each slot and its typed saved
input in that same order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot

abbrev N_boundHostStateRead := natBitEncoding
abbrev Socket_boundHostStateRead := checkerboardSocketPairBits
abbrev OldSlot := sumBitEncoding Socket_boundHostStateRead N_boundHostStateRead
abbrev OldHosts := listBitEncoding (listBitEncoding OldSlot)
abbrev BoundHostStateRead.Owners := listBitEncoding hostPassageBindingBits
open BoundHostStateRead
abbrev BoundHostStateRead.Slot := boundHostSlotBits
abbrev Word_boundHostStateRead := boundHostWordBits
abbrev BoundHostStateRead.Stored := hostOccurrenceStorageBits
abbrev Lookup_boundHostStateRead := optionBitEncoding boundHostOccurrenceBits
abbrev BoundHostStateRead.Read := listBitEncoding (prodBitEncoding Slot Lookup_boundHostStateRead)

def originalHostSlot : Program DegreeTwoHostSlot BoundHostSlot OldSlot Slot :=
  twoWaySumProgram (sumInl Socket_boundHostStateRead (sumBitEncoding N_boundHostStateRead N_boundHostStateRead))
    ((sumInr Socket_boundHostStateRead (sumBitEncoding N_boundHostStateRead N_boundHostStateRead)).comp (sumInl N_boundHostStateRead N_boundHostStateRead))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_boundHostStateRead := FieldedNonzeroConnectedInput D.residuePalette
abbrev I_boundHostStateRead := fieldedNonzeroConnectedInputBits D.residuePalette

/-- The original host grammar keeps its physical corner rows and
the common decoder directory. The host passage directory starts empty. -/
def framedInitialBoundHostStateProgram : Program (Input_boundHostStateRead D) BoundHostState (I_boundHostStateRead D) boundHostStateBits := by
  let entrance := framedCheckerboardReplayEntranceProgram D
  let head := prodBitEncoding (listBitEncoding (listBitEncoding physicalRootPortBits))
    (listBitEncoding checkerboardSocketPairBits)
  let body := prodBitEncoding OldHosts SymPlGH.NativeOwner.addressedWordBits
  let old := ((projectFirst OldHosts SymPlGH.NativeOwner.addressedWordBits).comp (projectSecond head body)).comp entrance
  let hosts := (mapFramedList (mapFramedList originalHostSlot)).comp old
  let storage := (framedInitialFringeDirectoryProgram D).fanout (constant (I_boundHostStateRead D) Owners [])
  exact storage.fanout hosts

/-- Keep the physical contour and resolve each saved slot, in
place. The result has one entry for each original slot. -/
def boundHostWordOccurrenceProgram : Program (HostOccurrenceStorage × List BoundHostSlot)
    (List (BoundHostSlot × Option BoundHostOccurrence)) (prodBitEncoding Stored Word_boundHostStateRead) Read :=
  retainedWordRow ((projectSecond Stored Slot).fanout boundHostOccurrenceProgram)

end SymPlGH.Record
