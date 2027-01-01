module

public import SymPlGH.Problem.Native.NativeOwnerRecordCompiler
public import SymPlGH.Problem.OccurrenceRosterCompiler
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Bind an owner instruction at its original physical corners

The same occurrence catalogue supplies the assignment chart and
the index of every local reader. Equal semantic names share a
logical variable even at different physical corners.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- An owner instruction bound at corners: its kind with optional corner addresses, and optional
    owner columns. -/
abbrev OwnerCornerInstruction (Kind : Type) (a w cols : ℕ) :=
  (Kind × (Fin a → Option CornerAddress)) × (Fin w → Option (OwnerColumn cols))

/-- The bit encoding of `OwnerCornerInstruction Kind a w cols`. -/
abbrev ownerCornerInstructionBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (OwnerCornerInstruction Kind a w cols) :=
  prodBitEncoding (prodBitEncoding kindBits
    (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))
    (finitePiBitEncoding (fun _ : Fin w => optionBitEncoding (ownerColumnBits cols)))

/-- The roster of owner corner instructions together with the label occurrences. -/
abbrev OwnerCornerRoster (Kind : Type) (a w cols : ℕ) :=
  List LabelOccurrence × (List (Fin cols → OwnerCornerInstruction Kind a w cols) × OwnerColumn cols)

/-- The bit encoding of `OwnerCornerRoster Kind a w cols`. -/
abbrev ownerCornerRosterBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (OwnerCornerRoster Kind a w cols) :=
  prodBitEncoding (listBitEncoding labelOccurrenceBits)
    (prodBitEncoding
      (listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols)))
      (ownerColumnBits cols))

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

abbrev OwnerPhysicalOccurrenceBindings.N := natBitEncoding
open OwnerPhysicalOccurrenceBindings
abbrev cornersBits := listBitEncoding cornerAddressBits
abbrev optionalCornerBits := optionBitEncoding cornerAddressBits
local notation "OldHeadBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => optionalCornerBits))
local notation "DepsBits" => finitePiBitEncoding (fun _ : Fin w => optionBitEncoding (ownerColumnBits cols))
local notation "Old" => OwnerCornerInstruction Kind a w cols
local notation "OldBits" => ownerCornerInstructionBits kindBits a w cols
local notation "Bound" => OwnerColumnInstruction Kind a w cols
local notation "BoundBits" => ownerColumnInstructionBits kindBits a w cols

def bindOwnerCornerProgram :
    Program (List CornerAddress × Old) Bound (prodBitEncoding cornersBits OldBits) BoundBits := by
  let input := prodBitEncoding cornersBits OldBits
  let corners := projectFirst cornersBits OldBits
  let row := projectSecond cornersBits OldBits
  let head := (projectFirst OldHeadBits DepsBits).comp row
  let kind := (projectFirst kindBits (finitePiBitEncoding (fun _ : Fin a => optionalCornerBits))).comp head
  let names := (projectSecond kindBits (finitePiBitEncoding (fun _ : Fin a => optionalCornerBits))).comp head
  let selected (i : Fin a) := (finitePiGet (fun _ : Fin a => optionalCornerBits) i).comp names
  let here (i : Fin a) :=
    (firstIndexFramedList cornerAddressBits).comp
      (((optionGetD cornerAddressBits (0,0)).comp (selected i)).fanout corners)
  let missing := (lengthFramedList cornerAddressBits).comp corners
  let resolve (i : Fin a) := (selectByBool N).comp (((optionIsSome cornerAddressBits).comp (selected i)).fanout
    ((here i).fanout missing))
  exact (kind.fanout (tableFixedPrograms input N resolve)).fanout ((projectSecond OldHeadBits DepsBits).comp row)

def bindOwnerCornerBundleProgram :
    Program (List CornerAddress × (Fin cols → Old)) (Fin cols → Bound)
      (prodBitEncoding cornersBits (finitePiBitEncoding (fun _ : Fin cols => OldBits)))
      (finitePiBitEncoding (fun _ : Fin cols => BoundBits)) := by
  let inTable := finitePiBitEncoding (fun _ : Fin cols => OldBits)
  let corners := projectFirst cornersBits inTable
  let columns := projectSecond cornersBits inTable
  exact tableFixedPrograms (prodBitEncoding cornersBits inTable) BoundBits fun c =>
    (bindOwnerCornerProgram kindBits).comp (corners.fanout
      ((finitePiGet (fun _ : Fin cols => OldBits) c).comp columns))

/-- Write the shared final chart and resolve the owner reads
in its representative-first occurrence order. -/
def ownerCornerRosterProgram :
    Program (OwnerCornerRoster Kind a w cols) (OwnerColumnRoster Kind a w cols × (ℕ × List ℕ))
      (ownerCornerRosterBits kindBits a w cols)
      (prodBitEncoding (ownerColumnRosterBits kindBits a w cols) nativeOccurrenceChartBits) := by
  let listRows := listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => OldBits))
  let rootBits := ownerColumnBits cols
  let source := listBitEncoding labelOccurrenceBits
  let roster := projectSecond source (prodBitEncoding listRows rootBits)
  let chart := occurrenceRosterProgram.comp (projectFirst source (prodBitEncoding listRows rootBits))
  let corners := (projectFirst cornersBits nativeOccurrenceChartBits).comp chart
  let read := (retainedWordRow (bindOwnerCornerBundleProgram kindBits)).comp
    (corners.fanout ((projectFirst listRows rootBits).comp roster))
  let root := (projectSecond listRows rootBits).comp roster
  exact (read.fanout root).fanout ((projectSecond cornersBits nativeOccurrenceChartBits).comp chart)

end SymPlGH.Record
