module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNumberedTipWord
public import SymPlGH.Problem.Native.NativeOwnerColumnAddresses
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# Issue a black-leaf norm operand from the live addressed record

The retiring dart selects the decoder's owner record. The word
address checks that it is the same occurrence. A baseline appends
the counit row. A trial appends the same counit and a bank probe,
whose several column reads all point to that one counit owner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

abbrev N_blackLeafNormOperand := natBitEncoding
abbrev BlackLeafNormOperand.Names := listBitEncoding N_blackLeafNormOperand
open BlackLeafNormOperand
abbrev BlackLeafNormOperand.Scope := prodBitEncoding Names Names

/-- All names in the operand, preceded by its exposed seam names. -/
abbrev NativeNormScope := List ℕ × List ℕ

/-- The word root and numbered owner at this original dart, with
its old exposed seam and the operand's complete occurrence names. -/
abbrev BlackLeafRecordSlot := ℕ × (ℕ × NativeNormScope)

/-- The bit encoding of `BlackLeafRecordSlot`. -/
abbrev blackLeafRecordSlotBits : BitEncoding BlackLeafRecordSlot :=
  prodBitEncoding N_blackLeafNormOperand (prodBitEncoding N_blackLeafNormOperand Scope)

local notation "Row" => Fin cols → OwnerColumnInstruction Kind a w cols
local notation "RowBits" => finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols)
local notation "RowsBits" => listBitEncoding RowBits
local notation "Directory" => listBitEncoding blackLeafRecordSlotBits
local notation "BindingBits" => ledgerBindingBits w a kindBits
local notation "TapeBits" => prodBitEncoding (listBitEncoding BindingBits) N_blackLeafNormOperand

/-- One current owner hierarchy and the original dart directory. -/
abbrev BlackLeafAddressedRecordState (Kind : Type) (a w cols : ℕ) :=
  List (Fin cols → OwnerColumnInstruction Kind a w cols) × List BlackLeafRecordSlot

/-- The bit encoding of `BlackLeafAddressedRecordState Kind a w cols`, as pairs of `RowsBits` and
    `Directory`. -/
abbrev blackLeafAddressedRecordStateBits : BitEncoding (BlackLeafAddressedRecordState Kind a w cols) :=
  prodBitEncoding RowsBits Directory

/-- A norm operand: ledger bindings, a count and a native word. -/
abbrev NativeNormOperand (Kind : Type) (a w : ℕ) :=
  (List (LedgerBinding Kind a w) × ℕ) × NativeNormScope

/-- The bit encoding of `NativeNormOperand Kind a w`, as pairs of `TapeBits` and `Scope`. -/
abbrev nativeNormOperandBits : BitEncoding (NativeNormOperand Kind a w) :=
  prodBitEncoding TapeBits Scope

/-- A local stencil selects its existing name slots or either of the
two appended host slots. Its child addresses stay on one owner. -/
abbrev DetachedNormRow (Kind : Type) (a w cols : ℕ) :=
  (Kind × (Fin a → ℕ ⊕ Fin 2)) × (Fin w → Option (Fin cols))

/-- Fill the indexed child columns of a single local owner row. -/
def DetachedNormRow.place (row : DetachedNormRow Kind a w cols) (parent width : ℕ) :
    OwnerColumnInstruction Kind a w cols :=
  ((row.1.1,fun j => (row.1.2 j).elim id (fun i => width + i.val)),
    fun j => (row.2 j).map (fun c => (parent,c)))

abbrev PlaceBits := prodBitEncoding N_blackLeafNormOperand N_blackLeafNormOperand

def placeDetachedNormRowProgram (row : DetachedNormRow Kind a w cols) :
    Program (ℕ × ℕ) (OwnerColumnInstruction Kind a w cols) PlaceBits
      (ownerColumnInstructionBits kindBits a w cols) := by
  let parent := projectFirst N_blackLeafNormOperand N_blackLeafNormOperand
  let width := projectSecond N_blackLeafNormOperand N_blackLeafNormOperand
  let label (j : Fin a) := match row.1.2 j with
    | .inl i => constant PlaceBits N_blackLeafNormOperand i
    | .inr i => add.comp (width.fanout (constant PlaceBits N_blackLeafNormOperand i.val))
  let children (j : Fin w) := match row.2 j with
    | none => constant PlaceBits (optionBitEncoding (ownerColumnBits cols)) none
    | some
        col => (optionSome (ownerColumnBits cols)).comp (parent.fanout (constant PlaceBits (finBitEncoding cols) col))
  exact ((constant PlaceBits kindBits row.1.1).fanout (tableFixedPrograms PlaceBits N_blackLeafNormOperand label)).fanout
    (tableFixedPrograms PlaceBits (optionBitEncoding (ownerColumnBits cols)) children)

def placeDetachedNormBundleProgram (rows : Fin cols → DetachedNormRow Kind a w cols) :
    Program (ℕ × ℕ) Row PlaceBits RowBits :=
  tableFixedPrograms PlaceBits (ownerColumnInstructionBits kindBits a w cols) (fun c =>
    placeDetachedNormRowProgram kindBits (rows c))

def detachedNormRailNamesProgram : Program (List ℕ) (List ℕ) Names Names := by
  let first := add.comp (naturalListSum.fanout (constant Names N_blackLeafNormOperand 1))
  let second := add.comp (naturalListSum.fanout (constant Names N_blackLeafNormOperand 2))
  exact listFixedPrograms Names N_blackLeafNormOperand [first,second]

local notation "Original" => BlackLeafAddressedRecordState Kind a w cols × BlackLeafNumberedTip
local notation "StateBits" => blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits
local notation "InputBits" => prodBitEncoding StateBits blackLeafNumberedTipBits
local notation "OperandBits" => nativeNormOperandBits (a := a) (w := w) kindBits

/-- The original dart selects the existing owner. On a stale word
address, the program uses the supplied fixed default operand. -/
def blackLeafNormOperandProgram (positive : 0 < cols) (column : Fin cols)
    (close : Fin cols → DetachedNormRow Kind a w cols) (trial : Option (Fin cols → DetachedNormRow Kind a w cols))
    (fallback : NativeNormOperand Kind a w) : Program Original (NativeNormOperand Kind a w) InputBits OperandBits := by
  let state := projectFirst StateBits blackLeafNumberedTipBits
  let numbered := projectSecond StateBits blackLeafNumberedTipBits
  let address := (projectFirst N_blackLeafNormOperand groupedWordStateBits).comp numbered
  let word := (projectSecond addressedWordBits N_blackLeafNormOperand).comp ((projectSecond N_blackLeafNormOperand groupedWordStateBits).comp numbered)
  let directory := (projectSecond RowsBits Directory).comp state
  let tables := (projectFirst RowsBits Directory).comp state
  let slot := (selectFramedListGetD blackLeafRecordSlotBits (0,(0,([],[])))).comp (address.fanout directory)
  let recordedWord := (projectFirst N_blackLeafNormOperand (prodBitEncoding N_blackLeafNormOperand Scope)).comp slot
  let recordData := (projectSecond N_blackLeafNormOperand (prodBitEncoding N_blackLeafNormOperand Scope)).comp slot
  let owner := (projectFirst N_blackLeafNormOperand Scope).comp recordData
  let scope := (projectSecond N_blackLeafNormOperand Scope).comp recordData
  let seam := (projectFirst Names Names).comp scope
  let names := (projectSecond Names Names).comp scope
  let width := (lengthFramedList N_blackLeafNormOperand).comp names
  let count := (lengthFramedList RowBits).comp tables
  let base := (placeDetachedNormBundleProgram kindBits close).comp (owner.fanout width)
  let append := appendFramedList RowBits
  let lifted := append.comp (tables.fanout ((singletonFramedList RowBits).comp base))
  let probeTape := match trial with
    | none => lifted
    | some probe =>
      let row := (placeDetachedNormBundleProgram kindBits probe).comp (count.fanout width)
      append.comp (lifted.fanout ((singletonFramedList RowBits).comp row))
  let answer := add.comp (count.fanout (constant InputBits N_blackLeafNormOperand (if trial.isSome then 1 else 0)))
  let atColumn := answer.fanout (constant InputBits (finBitEncoding cols) column)
  let tape := (ownerColumnEntryTapeProgram kindBits positive).comp (probeTape.fanout atColumn)
  let ports := match trial with
    | none => scope
    | some _ =>
      let rails := detachedNormRailNamesProgram.comp names
      let append := appendFramedList N_blackLeafNormOperand
      (append.comp (seam.fanout rails)).fanout (append.comp (names.fanout rails))
  let validWord := equal.comp (recordedWord.fanout word)
  let validRoot := lessThan.comp (owner.fanout count)
  let inDirectory := lessThan.comp (address.fanout ((lengthFramedList blackLeafRecordSlotBits).comp directory))
  let both := ofFiniteDomain (prodBitEncoding boolBitEncoding boolBitEncoding) boolBitEncoding
    (fun p => p.1 && p.2)
  let valid := both.comp (inDirectory.fanout (both.comp (validWord.fanout validRoot)))
  exact (selectByBool OperandBits).comp (valid.fanout ((tape.fanout ports).fanout
      (constant InputBits OperandBits fallback)))

attribute [local irreducible] ownerColumnEntryTapeProgram placeDetachedNormBundleProgram

end SymPlGH.Record
