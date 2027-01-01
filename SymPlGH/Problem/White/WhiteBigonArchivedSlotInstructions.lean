module

public import SymPlGH.Problem.White.WhiteBigonArchivedInstructions
public import SymPlGH.Problem.White.WhiteBigonAllocatedHostRows

/-!
# Print references to the new white-bigon archive owners

The directory distinguishes newly allocated passages from every
previous physical slot. A new passage resolves to its actual
owner number. Original slots reuse their measured local tapes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_whiteBigonArchivedSlotInstructions := natBitEncoding
abbrev B_whiteBigonArchivedSlotInstructions := boolBitEncoding
abbrev WhiteBigonArchivedSlotInstructions.Slot := boundHostSlotBits
open WhiteBigonArchivedSlotInstructions
abbrev WhiteBigonArchivedSlotInstructions.Store := hostOccurrenceStorageBits
abbrev WhiteBigonArchivedSlotInstructions.Instruction := archivedHostLocalInstructionBits
abbrev WhiteBigonArchivedSlotInstructions.Token := archivedHostTokenBits
abbrev WhiteBigonArchivedSlotInstructions.Tape := listBitEncoding Instruction
abbrev WhiteBigonArchivedSlotInstructions.Owners := listBitEncoding hostPassageBindingBits
abbrev WhiteBigonArchivedSlotInstructions.Param := prodBitEncoding N_whiteBigonArchivedSlotInstructions Store
abbrev WhiteBigonArchivedSlotInstructions.Binding := hostPassageBindingBits
abbrev Pair_whiteBigonArchivedSlotInstructions := prodBitEncoding N_whiteBigonArchivedSlotInstructions N_whiteBigonArchivedSlotInstructions

/-- The bit encoding of `Context × (ℕ × HostOccurrenceStorage)`, as pairs of `ctx` and `Param`. -/
abbrev whiteBigonArchivedSlotContextBits {Context : Type} (ctx : BitEncoding Context) :
    BitEncoding (Context × (ℕ × HostOccurrenceStorage)) := prodBitEncoding ctx Param

variable {Context : Type} (ctx : BitEncoding Context)
  (readOld : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction) (prodBitEncoding ctx Slot) Tape)

def passageIndexProgram : Program BoundHostSlot (Option ℕ) Slot (optionBitEncoding N_whiteBigonArchivedSlotInstructions) :=
  twoWaySumProgram (constant checkerboardSocketPairBits (optionBitEncoding N_whiteBigonArchivedSlotInstructions) none)
    (twoWaySumProgram (constant N_whiteBigonArchivedSlotInstructions (optionBitEncoding N_whiteBigonArchivedSlotInstructions) none) (optionSome N_whiteBigonArchivedSlotInstructions))

/-- Fresh physical passage addresses read the new owner row.
Every other old physical slot keeps its own supplied local tape. -/
def whiteBigonArchivedSlotInstructionsProgram :
    Program ((Context × (ℕ × HostOccurrenceStorage)) × BoundHostSlot) (List ArchivedHostLocalInstruction)
      (prodBitEncoding (whiteBigonArchivedSlotContextBits ctx) Slot) Tape := by
  let C := whiteBigonArchivedSlotContextBits ctx
  let data := projectFirst C Slot
  let slot := projectSecond C Slot
  let context := (projectFirst ctx Param).comp data
  let outside := readOld.comp (context.fanout slot)
  let state := (projectSecond ctx Param).comp data
  let base := (projectFirst N_whiteBigonArchivedSlotInstructions Store).comp state
  let storage := (projectSecond N_whiteBigonArchivedSlotInstructions Store).comp state
  let directory := (projectSecond rootFringeDirectoryBits Owners).comp storage
  let maybe := passageIndexProgram.comp slot
  let index := (optionGetD N_whiteBigonArchivedSlotInstructions 0).comp maybe
  let supported := (optionIsSome N_whiteBigonArchivedSlotInstructions).comp maybe
  let earlier := lessThan.comp (index.fanout base)
  let select := (ofFiniteDomain (prodBitEncoding B_whiteBigonArchivedSlotInstructions B_whiteBigonArchivedSlotInstructions) B_whiteBigonArchivedSlotInstructions (fun p => p.1 && !p.2)).comp
    (supported.fanout earlier)
  let binding := (selectFramedListGetD Binding ((0,0),false,(0,0))).comp (index.fanout directory)
  let owner := ((projectFirst N_whiteBigonArchivedSlotInstructions N_whiteBigonArchivedSlotInstructions).comp (projectFirst Pair_whiteBigonArchivedSlotInstructions (prodBitEncoding B_whiteBigonArchivedSlotInstructions Pair_whiteBigonArchivedSlotInstructions))).comp binding
  let issued := (singletonFramedList Instruction).comp ((sumInr Token N_whiteBigonArchivedSlotInstructions).comp owner)
  exact (selectByBool Tape).comp (select.fanout (issued.fanout outside))

variable {Strip : Type} (stripBits : BitEncoding Strip) (word : Program Strip ℕ stripBits N_whiteBigonArchivedSlotInstructions)

abbrev WhiteBigonArchivedSlotInstructions.Entries := listBitEncoding Tape
abbrev State_whiteBigonArchivedSlotInstructions := boundHostStateBits
local notation "Layers" => listBitEncoding (whiteBigonArchivedLayerBits stripBits)
local notation "Prior" => prodBitEncoding Entries (prodBitEncoding ctx Store)
local notation "After" => prodBitEncoding Layers State_whiteBigonArchivedSlotInstructions

/-- Append the same newly allocated white-bigon owners to the
local instruction table consumed by the shared postorder reader. -/
def whiteBigonAppendArchiveTapeProgram (address : Program Strip ℕ stripBits N_whiteBigonArchivedSlotInstructions) :
    Program ((List (List ArchivedHostLocalInstruction) × (Context × HostOccurrenceStorage)) ×
      (List (WhiteBigonArchivedLayer Strip) × BoundHostState)) (List (List ArchivedHostLocalInstruction))
      (prodBitEncoding Prior After) Entries := by
  let previous := projectFirst Prior After
  let next := projectSecond Prior After
  let code := (projectFirst Entries (prodBitEncoding ctx Store)).comp previous
  let old := (projectSecond Entries (prodBitEncoding ctx Store)).comp previous
  let context := (projectFirst ctx Store).comp old
  let before := (projectSecond ctx Store).comp old
  let entries := (projectSecond rootFringeDirectoryBits Owners).comp before
  let first := (lengthFramedList Binding).comp entries
  let layers := (projectFirst Layers State_whiteBigonArchivedSlotInstructions).comp next
  let storage := (projectFirst Store boundHostRosterBits).comp ((projectSecond Layers State_whiteBigonArchivedSlotInstructions).comp next)
  let placed := context.fanout (first.fanout storage)
  let instructions := whiteBigonArchivedInstructionsProgram (whiteBigonArchivedSlotContextBits ctx) stripBits
    (whiteBigonArchivedSlotInstructionsProgram ctx readOld) address
  exact (appendFramedList Tape).comp (code.fanout (instructions.comp (placed.fanout layers)))

end SymPlGH.Record
