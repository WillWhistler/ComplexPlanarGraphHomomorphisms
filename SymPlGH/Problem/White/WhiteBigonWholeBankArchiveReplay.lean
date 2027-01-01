module

public import SymPlGH.Problem.White.WhiteBigonWholeBankAtClock
public import SymPlGH.Problem.White.WhiteBigonRegisteredArchiveRead
public import SymPlGH.Problem.White.WhiteBigonRegisteredMergedHost

/-!
# Install the grouped bank in the shared live archive

The selected host splice consumes the same registered recipe
that reads the whole incoming bank at the retained gap. Its
unary instruction and the new live passage use the actual
registry and owner addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_whiteBigonWholeBankArchiveReplay := natBitEncoding
abbrev W_whiteBigonWholeBankArchiveReplay := addressedWordBits
abbrev Pair_whiteBigonWholeBankArchiveReplay := prodBitEncoding N_whiteBigonWholeBankArchiveReplay N_whiteBigonWholeBankArchiveReplay
abbrev WhiteBigonWholeBankArchiveReplay.Step := fieldedCheckerboardStepBits
open WhiteBigonWholeBankArchiveReplay
abbrev WhiteBigonWholeBankArchiveReplay.Store := hostOccurrenceStorageBits
abbrev WhiteBigonWholeBankArchiveReplay.Tape := listBitEncoding archivedHostLocalInstructionBits
abbrev Rows_whiteBigonWholeBankArchiveReplay := listBitEncoding Tape
abbrev WhiteBigonWholeBankArchiveReplay.Old := prodBitEncoding Rows_whiteBigonWholeBankArchiveReplay (prodBitEncoding Pair_whiteBigonWholeBankArchiveReplay boundHostStateBits)
abbrev WhiteBigonWholeBankArchiveReplay.BankBits := prodBitEncoding W_whiteBigonWholeBankArchiveReplay Pair_whiteBigonWholeBankArchiveReplay
/-- The bit encoding of a split bank archive. -/
abbrev whiteBigonWholeBankArchiveReplaySplit := prodBitEncoding BankBits (prodBitEncoding Rows_whiteBigonWholeBankArchiveReplay boundHostStateBits)
abbrev WhiteBigonWholeBankArchiveReplay.Layout := liveHostSlotDirectoryBits
abbrev WhiteBigonWholeBankArchiveReplay.Slot := boundHostSlotBits

/-- The input of the whole-bank archive replay: the whole-bank at-clock input and the archive rows. -/
abbrev WhiteBigonWholeBankArchiveInput (Context Mark Entry : Type) :=
  WhiteBigonWholeBankAtClockInput Context Mark Entry ×
      (List (List ArchivedHostLocalInstruction) × ((ℕ × ℕ) × BoundHostState))

/-- The output of the whole-bank archive replay: the grouped word with its handles, and the archive
    rows with the bound host state. -/
abbrev WhiteBigonWholeBankArchiveOutput (Entry : Type) :=
  ((AddressedWord × (ℕ × ℕ)) × (List (List ArchivedHostLocalInstruction) × BoundHostState)) ×
    (LiveHostSlotDirectory × List Entry)

variable {Context Mark Entry : Type} (ctx : BitEncoding Context) (markBits : BitEncoding Mark)
    (entryBits : BitEncoding Entry)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Strip" => whiteBigonWholeBankReceiptBits G k
local notation "Named" => registeredWhiteBigonStripBits Strip markBits
local notation "Registry" => listBitEncoding entryBits
local notation "Marks" => prodBitEncoding markBits markBits
local notation "Original" => prodBitEncoding Step (prodBitEncoding ctx Pair_whiteBigonWholeBankArchiveReplay)
local notation "Payload" => prodBitEncoding whiteBigonRimWordInputBits (prodBitEncoding Registry Marks)
local notation "RegisteredRecipe" => whiteBigonHostRecipeBits Slot Named
local notation "Clock" => whiteBigonWholeBankAtClockInputBits ctx markBits entryBits
local notation "Input" => prodBitEncoding Clock Old
local notation "Output" => prodBitEncoding whiteBigonWholeBankArchiveReplaySplit (prodBitEncoding Layout Registry)

variable (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonWholeBankArchiveReplay) Slot)
  (store : Program (WhiteBigonStripRegistryRow (ℕ × ScalarLedger G k) Mark) Entry
    (whiteBigonStripRegistryRowBits (whiteBigonWholeBankReceiptBits G k) markBits) entryBits)
  (layout : Program Context LiveHostSlotDirectory ctx Layout)

/-- Read the actual incoming word handle in the registered
whole-bank record. The unit and symbolic marks stay in the registry. -/
def whiteBigonRegisteredWholeBankWordProgram : Program (RegisteredWhiteBigonStrip (ℕ × E) Mark) ℕ Named N_whiteBigonWholeBankArchiveReplay :=
  (projectFirst N_whiteBigonWholeBankArchiveReplay (scalarLedgerBits G k)).comp (registeredWhiteBigonStripReceiptProgram Strip markBits)

/-- The grouped white-bigon move uses the common archive writer.
The two physical rows disappear and the exact merged row takes
their place in the returned directory. -/
def whiteBigonWholeBankArchiveReplayProgram
    (store : Program (WhiteBigonStripRegistryRow (ℕ × E) Mark) Entry
      (whiteBigonStripRegistryRowBits Strip markBits) entryBits)
    (layout : Program Context LiveHostSlotDirectory ctx Layout)
    (side : Bool) (fallback : BoundHostSlot)
    (left_mirror right_mirror : E →* E) (left right : E) (menu : List (NativePassageFactors E)) :
    Program (WhiteBigonWholeBankArchiveInput Context Mark Entry)
        (WhiteBigonWholeBankArchiveOutput Entry) Input Output :=
  let live := projectFirst Clock Old
  let original := (projectFirst Original Payload).comp live
  let step := (projectFirst Step (prodBitEncoding ctx Pair_whiteBigonWholeBankArchiveReplay)).comp original
  let context := (projectFirst ctx Pair_whiteBigonWholeBankArchiveReplay).comp ((projectSecond Step (prodBitEncoding ctx Pair_whiteBigonWholeBankArchiveReplay)).comp original)
  let previous := projectSecond Clock Old
  let archive := (projectFirst Rows_whiteBigonWholeBankArchiveReplay (prodBitEncoding Pair_whiteBigonWholeBankArchiveReplay boundHostStateBits)).comp previous
  let physical := (projectSecond Rows_whiteBigonWholeBankArchiveReplay (prodBitEncoding Pair_whiteBigonWholeBankArchiveReplay boundHostStateBits)).comp previous
  let before := (projectFirst Store boundHostRosterBits).comp ((projectSecond Pair_whiteBigonWholeBankArchiveReplay boundHostStateBits).comp physical)
  let written := (whiteBigonWholeBankAtClockProgram ctx markBits entryBits decode store side fallback
    left_mirror right_mirror left right menu).comp live
  let banks := (projectFirst BankBits (prodBitEncoding Registry RegisteredRecipe)).comp written
  let registered := (projectSecond BankBits (prodBitEncoding Registry RegisteredRecipe)).comp written
  let registry := (projectFirst Registry RegisteredRecipe).comp registered
  let recipe := (projectSecond Registry RegisteredRecipe).comp registered
  let base := (lengthFramedList Tape).comp archive
  let flags := (whiteBigonArchiveFlagsProgram side).comp step
  let word := whiteBigonRegisteredWholeBankWordProgram (G := G) (k := k) markBits
  let address := registeredWhiteBigonStripAddressProgram Strip markBits
  let body := (whiteBigonBoundHostStateProgram Named word).comp (((base.fanout flags).fanout physical).fanout recipe)
  let readOld := measuredWhiteBigonSlotInstructionsProgram ctx layout
  let nextArchive := (whiteBigonAppendArchiveTapeProgram ctx readOld Named address).comp
    ((archive.fanout (context.fanout before)).fanout body)
  let after := (projectSecond (listBitEncoding (whiteBigonArchivedLayerBits Named)) boundHostStateBits).comp body
  let newStorage := (projectFirst Store boundHostRosterBits).comp after
  let layouts := liveHostSlotDirectoryExtendStorageProgram.comp ((layout.comp context).fanout
      (before.fanout newStorage))
  (banks.fanout (nextArchive.fanout after)).fanout (layouts.fanout registry)

attribute [local irreducible] whiteBigonWholeBankAtClockProgram whiteBigonBoundHostStateProgram
  whiteBigonAppendArchiveTapeProgram liveHostSlotDirectoryExtendStorageProgram

end SymPlGH.Record
