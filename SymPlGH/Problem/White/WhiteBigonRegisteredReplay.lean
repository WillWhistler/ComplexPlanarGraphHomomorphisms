module

public import SymPlGH.Problem.White.WhiteBigonStripRegistry
public import SymPlGH.Problem.White.WhiteBigonMixedMeasuredLayouts

/-!
# Replay the original white bigon with its paid strip registry

The compact receipt is registered before the unary instruction
is emitted. Both results name the same appended row. The original
owner word, paid carrier and measured layout keep their provenance.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.Complexity.Structured

abbrev N_whiteBigonRegisteredReplay := natBitEncoding
abbrev WhiteBigonRegisteredReplay.Names := listBitEncoding N_whiteBigonRegisteredReplay
open WhiteBigonRegisteredReplay
abbrev Pair_whiteBigonRegisteredReplay := prodBitEncoding N_whiteBigonRegisteredReplay N_whiteBigonRegisteredReplay
abbrev WhiteBigonRegisteredReplay.Step := fieldedCheckerboardStepBits
abbrev WhiteBigonRegisteredReplay.Tape := listBitEncoding archivedHostLocalInstructionBits
abbrev Rows_whiteBigonRegisteredReplay := listBitEncoding Tape
abbrev WhiteBigonRegisteredReplay.Old := prodBitEncoding Rows_whiteBigonRegisteredReplay (prodBitEncoding Pair_whiteBigonRegisteredReplay boundHostStateBits)
abbrev WhiteBigonRegisteredReplay.Gaps := prodBitEncoding Names Names
abbrev WhiteBigonRegisteredReplay.Clock := whiteBigonAtClockInputBits
abbrev Map_whiteBigonRegisteredReplay := numericCheckerboardMapBits

variable {Context Kind : Type} {a w cols : ℕ} (ctx : BitEncoding Context) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits (prodBitEncoding N_whiteBigonRegisteredReplay (prodBitEncoding N_whiteBigonRegisteredReplay boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding N_whiteBigonRegisteredReplay boolBitEncoding) (wordBlockRouteBits cols))
  (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonRegisteredReplay) boundHostSlotBits)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols
local notation "Strip" => WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)
local notation "StripBits" => prodBitEncoding (whiteBigonNativeReplayRowBits G k) (optionBitEncoding Owner)
local notation "Carrier" => ((List Strip × NumericCheckerboardMap) × List ℕ) × List Bool
local notation
    "CarrierBits" => prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding StripBits) Map_whiteBigonRegisteredReplay) Names)
  (listBitEncoding boolBitEncoding)
local notation "Recipe" => whiteBigonHostRecipeBits boundHostSlotBits StripBits
local notation "LiveInput" => prodBitEncoding Clock (prodBitEncoding ctx Gaps)
local notation "Input" => prodBitEncoding LiveInput Old


variable {Coordinate Entry : Type} (coordinateBits : BitEncoding Coordinate) (entryBits : BitEncoding Entry)

abbrev State_whiteBigonRegisteredReplay := boundHostStateBits
abbrev WhiteBigonRegisteredReplay.Store := hostOccurrenceStorageBits
abbrev WhiteBigonRegisteredReplay.Layouts := liveHostSlotDirectoryBits

local notation "Registry" => listBitEncoding entryBits
local notation "Coordinates" => listBitEncoding (prodBitEncoding coordinateBits coordinateBits)
local notation "NewData" => prodBitEncoding Registry Coordinates
local notation "Registered" => registeredWhiteBigonStripBits StripBits coordinateBits
local notation "RegisteredRecipe" => whiteBigonHostRecipeBits boundHostSlotBits Registered
local notation "Layers" => listBitEncoding (whiteBigonArchivedLayerBits Registered)
local notation "ArchiveResult" => prodBitEncoding CarrierBits (prodBitEncoding Rows_whiteBigonRegisteredReplay State_whiteBigonRegisteredReplay)
local notation "Output" => prodBitEncoding ArchiveResult (prodBitEncoding Layouts Registry)

/-- The input of the registered white-bigon replay: the mixed archive input and the strip registry
    with its coordinates. -/
abbrev WhiteBigonRegisteredReplayInput (Context Coordinate Entry : Type) :=
  WhiteBigonMixedArchiveInput Context × (List Entry × List (Coordinate × Coordinate))

/-- Save the actual native strip rows, then install their paired
instructions and new bound layouts at the same chronological step. -/
def whiteBigonRegisteredReplayProgram
    (store : Program (WhiteBigonStripRegistryRow Strip Coordinate) Entry
      (whiteBigonStripRegistryRowBits StripBits coordinateBits) entryBits)
    (layout : Program Context LiveHostSlotDirectory ctx Layouts)
    (column : Fin cols) (side : Bool) (fallback : BoundHostSlot)
    (left_mirror right_mirror : E →* E) (left right : E) (menu : List (NativePassageFactors E)) :
    Program (WhiteBigonRegisteredReplayInput Context Coordinate Entry)
      ((Carrier × (List (List ArchivedHostLocalInstruction) × BoundHostState)) × (LiveHostSlotDirectory × List Entry))
      (prodBitEncoding Input NewData) Output := by
  let input := projectFirst Input NewData
  let registry := projectSecond Input NewData
  let live := (projectFirst LiveInput Old).comp input
  let atClock := (projectFirst Clock (prodBitEncoding ctx Gaps)).comp live
  let oldClock := prodBitEncoding (prodBitEncoding Map_whiteBigonRegisteredReplay whiteBigonOriginalBanksBits)
    (prodBitEncoding whiteBigonWordDirectoryBits (listBitEncoding labelOccurrenceBits))
  let step := (projectSecond oldClock Step).comp atClock
  let context := (projectFirst ctx Gaps).comp ((projectSecond Clock (prodBitEncoding ctx Gaps)).comp live)
  let old := (projectSecond LiveInput Old).comp input
  let archive := (projectFirst Rows_whiteBigonRegisteredReplay (prodBitEncoding Pair_whiteBigonRegisteredReplay State_whiteBigonRegisteredReplay)).comp old
  let physical := (projectSecond Rows_whiteBigonRegisteredReplay (prodBitEncoding Pair_whiteBigonRegisteredReplay State_whiteBigonRegisteredReplay)).comp old
  let oldStorage := (projectFirst Store boundHostRosterBits).comp ((projectSecond Pair_whiteBigonRegisteredReplay State_whiteBigonRegisteredReplay).comp physical)
  let paid := (whiteBigonCompactHostAtClockProgram ctx boundHostSlotBits kindBits kinds ports letter route decode
    column side fallback left_mirror right_mirror left right menu).comp live
  let carrier := (projectFirst CarrierBits Recipe).comp paid
  let recipe := (projectSecond CarrierBits Recipe).comp paid
  let registered := (whiteBigonRegisterStripsProgram boundHostSlotBits StripBits coordinateBits entryBits store).comp
    (registry.fanout recipe)
  let namedRecipe := (projectSecond Registry RegisteredRecipe).comp registered
  let nextRegistry := (projectFirst Registry RegisteredRecipe).comp registered
  let base := (lengthFramedList Tape).comp archive
  let flags := (whiteBigonArchiveFlagsProgram side).comp step
  let word := (whiteBigonArchivedPaidWordProgram Owner).comp (registeredWhiteBigonStripReceiptProgram StripBits
      coordinateBits)
  let placed := (whiteBigonBoundHostStateProgram Registered word).comp (((base.fanout flags).fanout physical).fanout
      namedRecipe)
  let readOld := measuredWhiteBigonSlotInstructionsProgram ctx layout
  let address := registeredWhiteBigonStripAddressProgram StripBits coordinateBits
  let addRows := whiteBigonAppendArchiveTapeProgram ctx readOld Registered address
  let nextArchive := addRows.comp ((archive.fanout (context.fanout oldStorage)).fanout placed)
  let nextState := (projectSecond Layers State_whiteBigonRegisteredReplay).comp placed
  let newStorage := (projectFirst Store boundHostRosterBits).comp nextState
  let newLayouts := liveHostSlotDirectoryExtendStorageProgram.comp
    ((layout.comp context).fanout (oldStorage.fanout newStorage))
  exact (carrier.fanout (nextArchive.fanout nextState)).fanout (newLayouts.fanout nextRegistry)

attribute [local irreducible] whiteBigonCompactHostAtClockProgram whiteBigonRegisterStripsProgram
  whiteBigonBoundHostStateProgram whiteBigonAppendArchiveTapeProgram liveHostSlotDirectoryExtendStorageProgram

end SymPlGH.Record
