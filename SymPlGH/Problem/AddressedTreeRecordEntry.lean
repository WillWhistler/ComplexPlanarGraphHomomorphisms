module

public import SymPlGH.Problem.Record.RecordCornerPinValue
public import SymPlGH.Problem.Record.RecordCornerChartCorrect

/-!
# Complete assignment reads of an addressed record tree

Each occurrence in the ordered chart reads its value from the same
assignment word. The resulting pins constrain the original postorder
tree and preserve the source pins. Inconsistent assignments have no
nonzero completion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Local Leaf Unary Binary : Type} {slots d width : ℕ}

/-- A postorder stencil word, original pins and ordered variable addresses. -/
abbrev AddressedTreeRecord (Local Leaf Unary Binary : Type) (d : ℕ) :=
  (List (FixedRecordInstruction Local Leaf Unary Binary) × List (CornerPin (Fin d))) ×
    List CornerAddress

/-- The bit encoding of `AddressedTreeRecord Local Leaf Unary Binary d`. -/
abbrev addressedTreeRecordBits (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
    (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) (d : ℕ) :
    BitEncoding (AddressedTreeRecord Local Leaf Unary Binary d) :=
  prodBitEncoding
    (prodBitEncoding (listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits))
      (listBitEncoding (cornerPinBits (finBitEncoding d))))
    (listBitEncoding cornerAddressBits)

local notation "C" => finBitEncoding d
local notation "Chart" => listBitEncoding cornerAddressBits
local notation "Word" => listBitEncoding C
local notation "Pins" => listBitEncoding (cornerPinBits C)

def cornerAssignmentPinProgram : Program (CornerAddress × Fin d) (CornerPin (Fin d))
    (prodBitEncoding cornerAddressBits C) (cornerPinBits C) :=
  let addr := projectFirst cornerAddressBits C
  let node := (projectFirst natBitEncoding natBitEncoding).comp addr
  let slot := (projectSecond natBitEncoding natBitEncoding).comp addr
  node.fanout (slot.fanout (projectSecond cornerAddressBits C))

def cornerAssignmentPinsProgram (fallback : Fin d) :
    Program (List CornerAddress × List (Fin d)) (List (CornerPin (Fin d))) (prodBitEncoding Chart Word) Pins :=
  (mapFramedList (cornerAssignmentPinProgram (d := d))).comp
    (zipFramedListsWithDefault cornerAddressBits C fallback)

variable [DecidableEq Local] [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d))
variable (F : ExactFieldPresentation)
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K) (fallback : Fin d)

local notation "Source" => AddressedTreeRecord Local Leaf Unary Binary d
local notation "SourceBits" => addressedTreeRecordBits localBits leafBits unaryBits binaryBits d
local notation "I" => listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)
local notation "Paid" => prodBitEncoding I Pins
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "PinValue" => fixedTableCornerPinValueProgram F localBits root C leafBits unaryBits binaryBits decode tables

/-- Read one full assignment without reordering its variable addresses.
The arity test makes the program total on encoded assignment words. -/
def addressedTreeRecordEntryProgram : Program (Source × List (Fin d)) F.K (prodBitEncoding SourceBits Word) E := by
  let context := projectFirst SourceBits Word
  let assign := projectSecond SourceBits Word
  let words := (projectFirst Paid Chart).comp context
  let tokens := (projectFirst I Pins).comp words
  let originalPins := (projectSecond I Pins).comp words
  let chart := (projectSecond Paid Chart).comp context
  let assignmentPins := (cornerAssignmentPinsProgram fallback).comp (chart.fanout assign)
  let allPins := (appendFramedList (cornerPinBits C)).comp (assignmentPins.fanout originalPins)
  let value := (PinValue).comp (tokens.fanout allPins)
  let aligned := equal.comp (((lengthFramedList cornerAddressBits).comp chart).fanout
    ((lengthFramedList C).comp assign))
  exact (selectByBool E).comp (aligned.fanout (value.fanout (constant (prodBitEncoding SourceBits Word) E 0)))

variable (tree : FixedRecordTree Local Leaf Unary Binary)
variable (pins : List (CornerPin (Fin d))) (chart : List CornerAddress)

local notation "Raw" => ((tree.postorder, pins), chart)
local notation "Reader" => addressedTreeRecordEntryProgram decode F localBits leafBits unaryBits binaryBits tables root fallback

end SymPlGH.Record
