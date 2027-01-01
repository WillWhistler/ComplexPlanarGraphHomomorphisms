module

public import SymPlGH.Problem.Degree.DegreeTwoProjectedBareArcs
public import SymPlGH.Problem.Degree.DegreeTwoPairedSavedArchive

/-!
# Save the interval selected by the numbered cyclic degree-two cut

The same selected row supplies both the centre sent to the paired
saved writer and the untouched exterior tape returned to the caller.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_degreeTwoSelectedBareSave := natBitEncoding
abbrev DegreeTwoSelectedBareSave.Step := fieldedCheckerboardStepBits
open DegreeTwoSelectedBareSave
abbrev DegreeTwoSelectedBareSave.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev DegreeTwoSelectedBareSave.Saved := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev DegreeTwoSelectedBareSave.Banks := prodBitEncoding Raw Saved
abbrev DegreeTwoSelectedBareSave.Clock := prodBitEncoding Step (prodBitEncoding Saved Saved)
abbrev DegreeTwoSelectedBareSave.Slot := archivedHostLocalSlotBits
abbrev DegreeTwoSelectedBareSave.Tape := listBitEncoding projectedHostTokenBits
abbrev DegreeTwoSelectedBareSave.Arcs := prodBitEncoding Tape Tape
abbrev Payload_degreeTwoSelectedBareSave := prodBitEncoding Raw Slot
abbrev Input_degreeTwoSelectedBareSave := prodBitEncoding Clock Payload_degreeTwoSelectedBareSave
abbrev DegreeTwoSelectedBareSave.Archive := prodBitEncoding N_degreeTwoSelectedBareSave Banks
abbrev DegreeTwoSelectedBareSave.SavedAndExterior := prodBitEncoding Archive Tape

/-- The input of the bare save. -/
abbrev DegreeTwoSelectedBareSaveInput :=
  (FieldedCheckerboardStep × (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))) ×
    (List (List ArchivedHostLocalInstruction) × ArchivedHostLocalSlot)

/-- The result of the bare save. -/
abbrev DegreeTwoSelectedBareSaveResult :=
  ℕ × Option ((ℕ × (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))) ×
    List ProjectedHostToken)

/-- Retain the selected live index and append the measured centre.
Return the exact exterior word for installation in that live row. -/
def degreeTwoSelectedBareSaveProgram :
    Program DegreeTwoSelectedBareSaveInput DegreeTwoSelectedBareSaveResult Input_degreeTwoSelectedBareSave
      (prodBitEncoding N_degreeTwoSelectedBareSave (optionBitEncoding SavedAndExterior)) := by
  let clock := projectFirst Clock Payload_degreeTwoSelectedBareSave
  let cut := degreeTwoSelectedProjectedBareArcsProgram.comp clock
  let parts := (projectSecond N_degreeTwoSelectedBareSave (optionBitEncoding Arcs)).comp cut
  let arcs := (optionGetD Arcs ([],[])).comp parts
  let projected := (projectFirst Saved Saved).comp ((projectSecond Step (prodBitEncoding Saved Saved)).comp clock)
  let rawSlot := projectSecond Clock Payload_degreeTwoSelectedBareSave
  let raw := (projectFirst Raw Slot).comp rawSlot
  let slot := (projectSecond Raw Slot).comp rawSlot
  let write := degreeTwoSavedArchiveAppendProgram.comp
    ((raw.fanout projected).fanout (slot.fanout ((projectFirst Tape Tape).comp arcs)))
  let exterior := (projectSecond Tape Tape).comp arcs
  let known := (optionSome SavedAndExterior).comp (write.fanout exterior)
  let result := (selectByBool (optionBitEncoding SavedAndExterior)).comp
    (((optionIsSome Arcs).comp parts).fanout (known.fanout (constant Input_degreeTwoSelectedBareSave (optionBitEncoding SavedAndExterior) none)))
  exact ((projectFirst N_degreeTwoSelectedBareSave (optionBitEncoding Arcs)).comp cut).fanout result

end SymPlGH.Record
