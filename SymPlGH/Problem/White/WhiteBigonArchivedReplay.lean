module

public import SymPlGH.Problem.White.WhiteBigonAllocatedHostRows
public import SymPlGH.Problem.ArchiveDegreeTwoReplay
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Archive the white-bigon host returned at its counted clock

The paid selector, the original retained control flags and the
new archive layers use the same chronological row. The output
carries both the paid map edit and the new shared host directory.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_whiteBigonArchivedReplay := natBitEncoding
abbrev WhiteBigonArchivedReplay.Names := listBitEncoding N_whiteBigonArchivedReplay
open WhiteBigonArchivedReplay
abbrev Pair_whiteBigonArchivedReplay := prodBitEncoding N_whiteBigonArchivedReplay N_whiteBigonArchivedReplay
abbrev WhiteBigonArchivedReplay.Step := fieldedCheckerboardStepBits
private abbrev Archive := selectedHostArchiveBits
private abbrev Old := prodBitEncoding Archive (prodBitEncoding Pair_whiteBigonArchivedReplay boundHostStateBits)
private abbrev Gaps := prodBitEncoding Names Names
private abbrev Clock := whiteBigonAtClockInputBits
private abbrev Map := numericCheckerboardMapBits

/-- Read both surviving original flags of the merged host. -/
def whiteBigonArchiveFlagsProgram (side : Bool) : Program FieldedCheckerboardStep (ℕ × ℕ) Step Pair_whiteBigonArchivedReplay := by
  let rows := whiteBigonOriginalHostRowsAtClockProgram
  let first := (projectFirst Names Names).comp rows
  let second := (projectSecond Names Names).comp rows
  let last := (selectFramedListGetD N_whiteBigonArchivedReplay 0).comp ((constant Names N_whiteBigonArchivedReplay 0).fanout (reverseFramedList N_whiteBigonArchivedReplay))
  exact if side then (last.comp second).fanout (last.comp first) else (last.comp first).fanout (last.comp second)

attribute [local irreducible] whiteBigonOriginalHostRowsAtClockProgram

variable {Context Kind : Type} {a w cols : ℕ} (ctx : BitEncoding Context) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits
      (prodBitEncoding N_whiteBigonArchivedReplay (prodBitEncoding N_whiteBigonArchivedReplay boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols)
    (prodBitEncoding N_whiteBigonArchivedReplay boolBitEncoding) (wordBlockRouteBits cols))
  (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonArchivedReplay) boundHostSlotBits)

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

end SymPlGH.Record
