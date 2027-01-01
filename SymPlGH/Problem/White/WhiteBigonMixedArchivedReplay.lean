module

public import SymPlGH.Problem.White.WhiteBigonArchivedReplay
public import SymPlGH.Problem.White.WhiteBigonArchivedSlotInstructions

/-!
# Append the counted white-bigon move to a mixed archive

The next owner uses the length of the literal instruction table.
The original flag selector and the paid compact host provide the
new layers, shared directory, and retained carrier of this step.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.Complexity.Structured

abbrev N_whiteBigonMixedArchivedReplay := natBitEncoding
abbrev WhiteBigonMixedArchivedReplay.Names := listBitEncoding N_whiteBigonMixedArchivedReplay
open WhiteBigonMixedArchivedReplay
abbrev Pair_whiteBigonMixedArchivedReplay := prodBitEncoding N_whiteBigonMixedArchivedReplay N_whiteBigonMixedArchivedReplay
abbrev WhiteBigonMixedArchivedReplay.Step := fieldedCheckerboardStepBits
abbrev WhiteBigonMixedArchivedReplay.Tape := listBitEncoding archivedHostLocalInstructionBits
abbrev Rows_whiteBigonMixedArchivedReplay := listBitEncoding Tape
abbrev WhiteBigonMixedArchivedReplay.Old := prodBitEncoding Rows_whiteBigonMixedArchivedReplay (prodBitEncoding Pair_whiteBigonMixedArchivedReplay boundHostStateBits)
abbrev WhiteBigonMixedArchivedReplay.Gaps := prodBitEncoding Names Names
abbrev WhiteBigonMixedArchivedReplay.Clock := whiteBigonAtClockInputBits
abbrev Map_whiteBigonMixedArchivedReplay := numericCheckerboardMapBits

/-- Both earlier host operations and white-bigon layers occupy
one chronological instruction table. -/
abbrev WhiteBigonMixedArchiveInput (Context : Type) :=
  (WhiteBigonAtClockInput × (Context × (List ℕ × List ℕ))) ×
    (List (List ArchivedHostLocalInstruction) × ((ℕ × ℕ) × BoundHostState))

variable {Context Kind : Type} {a w cols : ℕ} (ctx : BitEncoding Context) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits (prodBitEncoding N_whiteBigonMixedArchivedReplay (prodBitEncoding N_whiteBigonMixedArchivedReplay boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding N_whiteBigonMixedArchivedReplay boolBitEncoding) (wordBlockRouteBits cols))
  (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonMixedArchivedReplay) boundHostSlotBits)
  (readOld : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction)
    (prodBitEncoding ctx boundHostSlotBits) Tape)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols
local notation "Strip" => WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)
local notation "StripBits" => prodBitEncoding (whiteBigonNativeReplayRowBits G k) (optionBitEncoding Owner)
local notation "Carrier" => ((List Strip × NumericCheckerboardMap) × List ℕ) × List Bool
local notation
    "CarrierBits" => prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding StripBits) Map_whiteBigonMixedArchivedReplay) Names)
  (listBitEncoding boolBitEncoding)
local notation "Recipe" => whiteBigonHostRecipeBits boundHostSlotBits StripBits
local notation "LiveInput" => prodBitEncoding Clock (prodBitEncoding ctx Gaps)
local notation "Input" => prodBitEncoding LiveInput Old

/-- Install the original paid host and append its literal unary
instructions at the actual mixed archive length. -/
def whiteBigonMixedArchiveReplayProgram (address : Program Strip ℕ StripBits N_whiteBigonMixedArchivedReplay) (column : Fin cols) (side : Bool)
    (fallback : BoundHostSlot)
    (left_mirror right_mirror : E →* E) (left right : E) (menu : List (NativePassageFactors E)) :
    Program (WhiteBigonMixedArchiveInput Context)
      (Carrier × (List (List ArchivedHostLocalInstruction) × BoundHostState)) Input
      (prodBitEncoding CarrierBits (prodBitEncoding Rows_whiteBigonMixedArchivedReplay boundHostStateBits)) := by
  let live := projectFirst LiveInput Old
  let selected := (projectFirst Clock (prodBitEncoding ctx Gaps)).comp live
  let oldClock := prodBitEncoding (prodBitEncoding Map_whiteBigonMixedArchivedReplay whiteBigonOriginalBanksBits)
    (prodBitEncoding whiteBigonWordDirectoryBits (listBitEncoding labelOccurrenceBits))
  let step := (projectSecond oldClock Step).comp selected
  let context := (projectFirst ctx Gaps).comp ((projectSecond Clock (prodBitEncoding ctx Gaps)).comp live)
  let old := projectSecond LiveInput Old
  let archive := (projectFirst Rows_whiteBigonMixedArchivedReplay (prodBitEncoding Pair_whiteBigonMixedArchivedReplay boundHostStateBits)).comp old
  let physical := (projectSecond Rows_whiteBigonMixedArchivedReplay (prodBitEncoding Pair_whiteBigonMixedArchivedReplay boundHostStateBits)).comp old
  let oldStorage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp
    ((projectSecond Pair_whiteBigonMixedArchivedReplay boundHostStateBits).comp physical)
  let compiled := (whiteBigonCompactHostAtClockProgram ctx boundHostSlotBits kindBits kinds ports letter route decode
    column side fallback left_mirror right_mirror left right menu).comp live
  let carrier := (projectFirst CarrierBits Recipe).comp compiled
  let recipe := (projectSecond CarrierBits Recipe).comp compiled
  let base := (lengthFramedList Tape).comp archive
  let flags := (whiteBigonArchiveFlagsProgram side).comp step
  let write := whiteBigonBoundHostStateProgram StripBits (whiteBigonArchivedPaidWordProgram Owner)
  let placed := write.comp (((base.fanout flags).fanout physical).fanout recipe)
  let addRows := whiteBigonAppendArchiveTapeProgram ctx readOld StripBits address
  let nextArchive := addRows.comp ((archive.fanout (context.fanout oldStorage)).fanout placed)
  let nextState := (projectSecond (listBitEncoding (whiteBigonArchivedLayerBits StripBits))
      boundHostStateBits).comp placed
  exact carrier.fanout (nextArchive.fanout nextState)

end SymPlGH.Record
