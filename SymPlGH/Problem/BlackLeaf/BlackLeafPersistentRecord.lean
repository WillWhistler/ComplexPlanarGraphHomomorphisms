module

public import SymPlGH.Problem.BlackLeaf.BlackLeafCopyAtSewnCut
public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedRecord
public import SymPlGH.Problem.Numbered.NumberedDetachedOwnerWrite
public import SymPlGH.Complexity.Structured.OptionBindWithRetained

/-!
# Keep the issued root and structural COPY rows through detachment

The local norm probe binds occurrences before evaluation. Its
structural COPY rows retain the raw port numbers and can be saved
beside the earlier instructions on their original addresses.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2450

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "RawBundle" => Fin cols → OwnerCornerInstruction Kind a w cols
local notation "Owner" => BlackLeafOwnerQuery Kind a w cols
local notation "OwnerBits" => blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits
local notation
    "Tape" => listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols))
local notation
    "Bound" => listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols))
abbrev N_blackLeafPersistentRecord := natBitEncoding
abbrev Root_blackLeafPersistentRecord := blackLeafDetachedRecordRootBits
abbrev BlackLeafPersistentRecord.Receipt := blackLeafDetachedOwnerReceiptBits
open BlackLeafPersistentRecord
local notation "Cut" => prodBitEncoding OwnerBits Receipt
local notation "In" => prodBitEncoding Tape Cut
local notation "Saved" => prodBitEncoding Root_blackLeafPersistentRecord Tape

attribute [local irreducible] blackLeafDetachedRecordRootProgram blackLeafCopySuffixProgram

/-- Append only the executed COPY suffix. The archived root was
selected at the same retiring flag and uses the same row numbers. -/
def blackLeafPersistentRecordProgram :
    Program (List RawBundle × (Owner × BlackLeafDetachedOwnerReceipt))
      (Option (BlackLeafDetachedRecordRoot × List RawBundle)) In (optionBitEncoding Saved) := by
  let raw := projectFirst Tape Cut
  let entered := projectSecond Tape Cut
  let position := (lengthFramedList (finitePiBitEncoding
      (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols))).comp raw
  let owner := (projectFirst OwnerBits Receipt).comp entered
  let rows := (projectFirst Bound (listBitEncoding blackLeafRecordSlotBits)).comp
    ((projectFirst (blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits)
        blackLeafNumberedTipBits).comp owner)
  let copied := (blackLeafCopySuffixProgram kindBits).comp (position.fanout rows)
  let withTape := (appendFramedList (finitePiBitEncoding
      (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols))).comp
    (raw.fanout copied)
  let root := (blackLeafDetachedRecordRootProgram kindBits).comp entered
  exact (mapOptionWithRetained (projectSecond Root_blackLeafPersistentRecord Tape) (((0,false),0,0,0),0,[],[])).comp (root.fanout withTape)

abbrev Sites_blackLeafPersistentRecord := listBitEncoding N_blackLeafPersistentRecord
abbrev BlackLeafPersistentRecord.Numbered := numberedFoldedReplayOwnersBits
local notation "Before" => prodBitEncoding Numbered Tape
local notation "OnCut" => prodBitEncoding Sites_blackLeafPersistentRecord Cut

attribute [local irreducible] blackLeafPersistentRecordProgram numberedDetachedOwnerWriteProgram

/-- Update the stable owner directory and raw instructions using
the root read from the same issued norm completion. -/
def numberedDetachedOwnerRecordProgram :
    Program ((NumberedFoldedReplayOwners × List RawBundle) ×
        (List ℕ × (Owner × BlackLeafDetachedOwnerReceipt)))
      (Option (NumberedFoldedReplayOwners × List RawBundle))
      (prodBitEncoding Before OnCut) (optionBitEncoding Before) := by
  let old := projectFirst Before OnCut
  let owners := (projectFirst Numbered Tape).comp old
  let raw := (projectSecond Numbered Tape).comp old
  let cut := projectSecond Before OnCut
  let retired := (projectFirst Sites_blackLeafPersistentRecord Cut).comp cut
  let receipt := (projectSecond Sites_blackLeafPersistentRecord Cut).comp cut
  let record := (blackLeafPersistentRecordProgram kindBits).comp (raw.fanout receipt)
  let data := prodBitEncoding Numbered Sites_blackLeafPersistentRecord
  let inside := prodBitEncoding Saved data
  have finish : Program ((BlackLeafDetachedRecordRoot × List RawBundle) × (NumberedFoldedReplayOwners × List ℕ))
      (Option (NumberedFoldedReplayOwners × List RawBundle)) inside (optionBitEncoding Before) := by
    let ready := projectFirst Saved data
    let tape := (projectSecond Root_blackLeafPersistentRecord Tape).comp ready
    let root := (projectFirst Root_blackLeafPersistentRecord Tape).comp ready
    let request := (associateRightProduct Numbered Sites_blackLeafPersistentRecord Root_blackLeafPersistentRecord).comp
      ((projectSecond Saved data).fanout root)
    let write := numberedDetachedOwnerWriteProgram.comp request
    exact (mapOptionWithRetained (projectSecond Numbered Tape) (((([],[]),[]),[],0,[]),[])).comp
      (write.fanout tape)
  exact (bindOptionWithRetained finish ((((0,false),0,0,0),0,[],[]),[])).comp
    (record.fanout (owners.fanout retired))

end SymPlGH.Record
