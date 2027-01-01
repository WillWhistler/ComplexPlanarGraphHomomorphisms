module

public import SymPlGH.Problem.White.WhiteBigonMixedArchivedReplay
public import SymPlGH.Problem.Live.LiveHostSlotDirectoryAppendPassages
public import SymPlGH.Problem.Live.LiveHostSlotDirectory
public import SymPlGH.Problem.Live.LiveHostReferenceCensus
public import SymPlGH.Problem.White.WhiteBigonMixedArchiveReferences
public import SymPlGH.Problem.BoundHostArchiveCensus

/-!
# Replay the measured white-bigon archive and its layouts

The old operand tapes come from the same directory that receives
the new whole-passage layouts. Each new key comes from the actual
updated binding directory at the counted white-bigon step.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.Complexity.Structured

abbrev N_whiteBigonMixedMeasuredLayouts := natBitEncoding
private abbrev Names := listBitEncoding N_whiteBigonMixedMeasuredLayouts
private abbrev Pair := prodBitEncoding N_whiteBigonMixedMeasuredLayouts N_whiteBigonMixedMeasuredLayouts
private abbrev Step := fieldedCheckerboardStepBits
abbrev WhiteBigonMixedMeasuredLayouts.Tape := listBitEncoding archivedHostLocalInstructionBits
open WhiteBigonMixedMeasuredLayouts
private abbrev Rows := listBitEncoding Tape
private abbrev Old := prodBitEncoding Rows (prodBitEncoding Pair boundHostStateBits)
private abbrev Gaps := prodBitEncoding Names Names
private abbrev Clock := whiteBigonAtClockInputBits
private abbrev Map := numericCheckerboardMapBits

variable {Context Kind : Type} {a w cols : ℕ} (ctx : BitEncoding Context) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits (prodBitEncoding N_whiteBigonMixedMeasuredLayouts (prodBitEncoding N_whiteBigonMixedMeasuredLayouts boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding N_whiteBigonMixedMeasuredLayouts boolBitEncoding) (wordBlockRouteBits cols))
  (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonMixedMeasuredLayouts) boundHostSlotBits)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols
local notation "Strip" => WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)
local notation "StripBits" => prodBitEncoding (whiteBigonNativeReplayRowBits G k) (optionBitEncoding Owner)
local notation "Carrier" => ((List Strip × NumericCheckerboardMap) × List ℕ) × List Bool
local notation
    "CarrierBits" => prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding StripBits) Map) Names)
  (listBitEncoding boolBitEncoding)
local notation "Recipe" => whiteBigonHostRecipeBits boundHostSlotBits StripBits
local notation "LiveInput" => prodBitEncoding Clock (prodBitEncoding ctx Gaps)
local notation "Input" => prodBitEncoding LiveInput Old

abbrev WhiteBigonMixedMeasuredLayouts.Layouts := liveHostSlotDirectoryBits
private abbrev Store := hostOccurrenceStorageBits
private abbrev State := boundHostStateBits
private abbrev ArchiveState := prodBitEncoding Rows State

local notation "Result" => prodBitEncoding CarrierBits ArchiveState

/-- Read a retained old slot from the live measured directory
carried in the supplied context. -/
def measuredWhiteBigonSlotInstructionsProgram (layout : Program Context LiveHostSlotDirectory ctx Layouts) :
    Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction)
      (prodBitEncoding ctx boundHostSlotBits) Tape :=
  liveHostSlotInstructionsProgram.comp ((layout.comp (projectFirst ctx boundHostSlotBits)).fanout
    (projectSecond ctx boundHostSlotBits))

attribute [local irreducible] whiteBigonMixedArchiveReplayProgram

end SymPlGH.Record
