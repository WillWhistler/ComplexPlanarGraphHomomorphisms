module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenStack
public import SymPlGH.Problem.BlackLeaf.BlackLeafFringeOwnerRead
public import SymPlGH.Problem.BlackLeaf.BlackLeafHostOwnerProduct

/-!
# Write the placed host owner at the retiring numbered cut

The old owners are selected by the actual replay's original
ordered fringe names and paid handles. The owner array is
extended on that same receipt and the old owners keep their scopes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackLeafNumberedHostOwner := natBitEncoding
abbrev BlackLeafNumberedHostOwner.Slot := blackLeafRecordSlotBits
open BlackLeafNumberedHostOwner
abbrev BlackLeafNumberedHostOwner.Slots := listBitEncoding Slot
abbrev BlackLeafNumberedHostOwner.Directory := listBitEncoding (optionBitEncoding Slot)
abbrev BlackLeafNumberedHostOwner.Step := fieldedCheckerboardStepBits
abbrev BlackLeafNumberedHostOwner.Paid := blackLeafStackSortedRuntimeOutputBits
abbrev BlackLeafNumberedHostOwner.AtStep := prodBitEncoding Step Paid
private abbrev Measured := prodBitEncoding Step blackBigonStackSortedOutputBits
abbrev PaidTip := blackLeafNumberedTipBits
abbrev BlackLeafNumberedHostOwner.Scope := prodBitEncoding (listBitEncoding N_blackLeafNumberedHostOwner) (listBitEncoding N_blackLeafNumberedHostOwner)

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w)

/-- The input of the numbered host owner. -/
abbrev BlackLeafNumberedHostOwnerInput (Kind : Type) (a w cols : ℕ) :=
  ((List (Fin cols → OwnerColumnInstruction Kind a w cols) × ℕ) × BlackLeafFringeOwnerDirectory) ×
    (FieldedCheckerboardStep × BlackLeafStackSortedRuntimeOutput)

/-- The output of the numbered host owner. -/
abbrev BlackLeafNumberedHostOwnerOutput (Kind : Type) (a w cols : ℕ) :=
  List BlackLeafRecordSlot × (List (Fin cols → OwnerColumnInstruction Kind a w cols) × ℕ)

local notation "Row" => Fin cols → OwnerColumnInstruction Kind a w cols
local notation "RowBits" => finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols)
local notation "Rows" => listBitEncoding RowBits
local notation "Roster" => prodBitEncoding Rows N_blackLeafNumberedHostOwner
local notation "Input" => prodBitEncoding (prodBitEncoding Roster Directory) AtStep
local notation "Output" => prodBitEncoding Slots Roster

def installHostProductProgram : Program (List BlackLeafRecordSlot × (List Row × ℕ))
    (List Row × ℕ) (prodBitEncoding Slots Roster) Roster := by
  let owner := (projectFirst N_blackLeafNumberedHostOwner Scope).comp (projectSecond N_blackLeafNumberedHostOwner (prodBitEncoding N_blackLeafNumberedHostOwner Scope))
  let members := (mapFramedList owner).comp (projectFirst Slots Roster)
  exact (blackLeafHostOwnerProductProgram kindBits kinds ports).comp
    ((projectSecond Slots Roster).fanout members)

/-- Issue the measured host group on the same numbered receipt
as the retired tip. No new row is read from an unplaced fringe. -/
def blackLeafNumberedHostOwnerProgram : Program (BlackLeafNumberedHostOwnerInput Kind a w cols)
    (Option (BlackLeafNumberedHostOwnerOutput Kind a w cols)) Input (optionBitEncoding Output) := by
  let state := projectFirst (prodBitEncoding Roster Directory) AtStep
  let rows := (projectFirst Roster Directory).comp state
  let size := (lengthFramedList RowBits).comp ((projectFirst Rows N_blackLeafNumberedHostOwner).comp rows)
  let directory := (projectSecond Roster Directory).comp state
  let step := (projectFirst Step Paid).comp (projectSecond (prodBitEncoding Roster Directory) AtStep)
  let receipt := (projectFirst blackBigonStackSortedOutputBits PaidTip).comp
    ((projectSecond Step Paid).comp (projectSecond (prodBitEncoding Roster Directory) AtStep))
  let read := blackLeafFringeOwnersAtStepProgram.comp ((directory.fanout size).fanout (step.fanout receipt))
  exact (mapOptionWithRetained (installHostProductProgram kindBits kinds ports) []).comp (read.fanout rows)

end SymPlGH.Record
