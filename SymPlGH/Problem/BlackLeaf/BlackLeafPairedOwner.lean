module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNumberedHostOwner
public import SymPlGH.Problem.BlackLeaf.BlackLeafFinishedFactors

/-!
# Issue the grouped owner of the exact retiring tip

The selected host members use their original paid placements.
The transported tip and the unit are checked at the two
addresses in the finishing recipe. One new owner refers to the
two earlier factors and keeps the actual bent output address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackLeafPairedOwner := natBitEncoding
abbrev B_blackLeafPairedOwner := boolBitEncoding
abbrev BlackLeafPairedOwner.Slot := blackLeafRecordSlotBits
open BlackLeafPairedOwner
abbrev BlackLeafPairedOwner.Slots := listBitEncoding Slot
abbrev BlackLeafPairedOwner.Directory := listBitEncoding (optionBitEncoding Slot)
abbrev Pair_blackLeafPairedOwner := prodBitEncoding N_blackLeafPairedOwner N_blackLeafPairedOwner
abbrev Enough := prodBitEncoding N_blackLeafPairedOwner (prodBitEncoding Slot Slot)
abbrev FactorRead := prodBitEncoding Enough (prodBitEncoding N_blackLeafPairedOwner Pair_blackLeafPairedOwner)
abbrev BlackLeafPairedOwner.Tip := blackLeafNumberedTipBits
abbrev BlackLeafPairedOwner.Step := fieldedCheckerboardStepBits
abbrev BlackLeafPairedOwner.Run := blackLeafStackSortedRuntimeOutputBits
abbrev BlackLeafPairedOwner.Clock := prodBitEncoding Step Run
abbrev BlackLeafPairedOwner.Scope := prodBitEncoding (listBitEncoding N_blackLeafPairedOwner) (listBitEncoding N_blackLeafPairedOwner)

def factorOwnersAgreeProgram : Program
    ((ℕ × (BlackLeafRecordSlot × BlackLeafRecordSlot)) × (ℕ × ℕ × ℕ)) Bool FactorRead B_blackLeafPairedOwner := by
  let context := projectFirst Enough (prodBitEncoding N_blackLeafPairedOwner Pair_blackLeafPairedOwner)
  let count := (projectFirst N_blackLeafPairedOwner (prodBitEncoding Slot Slot)).comp context
  let assigned := (projectSecond N_blackLeafPairedOwner (prodBitEncoding Slot Slot)).comp context
  let unit := (projectFirst Slot Slot).comp assigned
  let carried := (projectSecond Slot Slot).comp assigned
  let word := projectFirst N_blackLeafPairedOwner (prodBitEncoding N_blackLeafPairedOwner Scope)
  let owner := (projectFirst N_blackLeafPairedOwner Scope).comp (projectSecond N_blackLeafPairedOwner (prodBitEncoding N_blackLeafPairedOwner Scope))
  let factors := (projectSecond N_blackLeafPairedOwner Pair_blackLeafPairedOwner).comp (projectSecond Enough (prodBitEncoding N_blackLeafPairedOwner Pair_blackLeafPairedOwner))
  let atCarried := (projectFirst N_blackLeafPairedOwner N_blackLeafPairedOwner).comp factors
  let atUnit := (projectSecond N_blackLeafPairedOwner N_blackLeafPairedOwner).comp factors
  let agree : Program _ _ (prodBitEncoding Slot N_blackLeafPairedOwner) B_blackLeafPairedOwner :=
    equal.comp ((word.comp (projectFirst Slot N_blackLeafPairedOwner)).fanout (projectSecond Slot N_blackLeafPairedOwner))
  let original := andBoolProgram.comp ((agree.comp (unit.fanout atUnit)).fanout
    (agree.comp (carried.fanout atCarried)))
  let older := andBoolProgram.comp ((lessThan.comp ((owner.comp unit).fanout count)).fanout
    (lessThan.comp ((owner.comp carried).fanout count)))
  exact andBoolProgram.comp (original.fanout older)

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w)

/-- The input of the paired owner. -/
abbrev BlackLeafPairedOwnerInput (Kind : Type) (a w cols : ℕ) :=
  ((BlackLeafAddressedRecordState Kind a w cols × BlackLeafFringeOwnerDirectory) ×
    (BlackLeafRecordSlot × BlackLeafRecordSlot)) ×
  ((FieldedCheckerboardStep × BlackLeafStackSortedRuntimeOutput) × NativeNormScope)

local notation "Row" => Fin cols → OwnerColumnInstruction Kind a w cols
local notation "RowBits" => finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols)
local notation "Rows" => listBitEncoding RowBits
local notation "State" => blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits
local notation "StateDir" => prodBitEncoding State Directory
local notation "Owners" => prodBitEncoding StateDir (prodBitEncoding Slot Slot)
local notation "Input" => prodBitEncoding Owners (prodBitEncoding Clock Scope)
local notation "Host" => prodBitEncoding Slots (prodBitEncoding Rows N_blackLeafPairedOwner)
local notation "Output" => blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits

/-- Keep both physical factor handles from the actual finishing
recipe when installing the norm owner's two children. -/
def blackLeafPairedOwnerProgram : Program (BlackLeafPairedOwnerInput Kind a w cols)
    (Option (BlackLeafOwnerQuery Kind a w cols)) Input (optionBitEncoding Output) := by
  let old := projectFirst Owners (prodBitEncoding Clock Scope)
  let scope := (projectSecond Clock Scope).comp (projectSecond Owners (prodBitEncoding Clock Scope))
  let clock := (projectFirst Clock Scope).comp (projectSecond Owners (prodBitEncoding Clock Scope))
  let tip := ((projectSecond blackBigonStackSortedOutputBits Tip).comp (projectSecond Step Run)).comp clock
  let chosen := blackLeafPreCounitFactorsProgram.comp tip
  let oldState := (projectFirst State Directory).comp ((projectFirst StateDir (prodBitEncoding Slot Slot)).comp old)
  let dir := (projectSecond State Directory).comp ((projectFirst StateDir (prodBitEncoding Slot Slot)).comp old)
  let rows := (projectFirst Rows Slots).comp oldState
  let census := (projectSecond Rows Slots).comp oldState
  let count := (lengthFramedList RowBits).comp rows
  let selected := (projectSecond StateDir (prodBitEncoding Slot Slot)).comp old
  let owner := (projectFirst N_blackLeafPairedOwner Scope).comp (projectSecond N_blackLeafPairedOwner (prodBitEncoding N_blackLeafPairedOwner Scope))
  let ended := owner.comp ((projectFirst Slot Slot).comp selected)
  let moved := owner.comp ((projectSecond Slot Slot).comp selected)
  let host := (blackLeafNumberedHostOwnerProgram kindBits kinds ports).comp
    (((rows.fanout ended).fanout dir).fanout clock)
  let factors := (optionGetD (prodBitEncoding N_blackLeafPairedOwner Pair_blackLeafPairedOwner) (0,0,0)).comp chosen
  let agrees := factorOwnersAgreeProgram.comp ((count.fanout selected).fanout factors)
  let present := andBoolProgram.comp (((optionIsSome (prodBitEncoding N_blackLeafPairedOwner Pair_blackLeafPairedOwner)).comp chosen).fanout
    (andBoolProgram.comp (((optionIsSome Host).comp host).fanout agrees)))
  let installed := (projectSecond Slots (prodBitEncoding Rows N_blackLeafPairedOwner)).comp
    ((optionGetD Host ([],[],0)).comp host)
  let grown := (projectFirst Rows N_blackLeafPairedOwner).comp installed
  let hostRoot := (projectSecond Rows N_blackLeafPairedOwner).comp installed
  let bent := blackLeafRetiredStateProgram.comp tip
  let query := (grown.fanout census).fanout bent
  let grouped := (blackLeafGroupedOwnerProgram kindBits kinds ports).comp (query.fanout
      ((hostRoot.fanout moved).fanout scope))
  let out := optionBitEncoding Output
  exact (selectByBool out).comp
    (present.fanout (((optionSome Output).comp grouped).fanout (constant Input out none)))

attribute [local irreducible] blackLeafNumberedHostOwnerProgram blackLeafRetiredStateProgram
  blackLeafPreCounitFactorsProgram blackLeafGroupedOwnerProgram

end SymPlGH.Record
