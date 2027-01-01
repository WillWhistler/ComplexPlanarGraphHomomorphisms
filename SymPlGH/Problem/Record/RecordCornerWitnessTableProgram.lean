module

public import SymPlGH.Problem.Record.RecordCornerChartProgram
public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalShortRowsProgram

/-!
# Physical witness rows from an ordered corner chart

Each printed coordinate/value key adds one pin at the chart address. The
same chart and original pin word are retained. Undefined queries use the
short-row encoding, and the original pins also have a base query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

section AddressedWitness

variable {Context D : Type} (contextBits : BitEncoding Context) (valueBits : BitEncoding D)
variable (search : Program ((Context × List (CornerPin D)) × List CornerAddress) (Option (List D))
  (prodBitEncoding (prodBitEncoding contextBits (listBitEncoding (cornerPinBits valueBits)))
    (listBitEncoding cornerAddressBits)) (optionBitEncoding (listBitEncoding valueBits)))

local notation "PinBits" => cornerPinBits valueBits
local notation "PinsBits" => listBitEncoding PinBits
local notation "PinnedBits" => prodBitEncoding contextBits PinsBits
local notation "RowBits" => listBitEncoding valueBits
local notation "KeyBits" => prodBitEncoding natBitEncoding valueBits
local notation "ChartBits" => listBitEncoding cornerAddressBits
local notation "Source" => (Context × List (CornerPin D)) × List CornerAddress
local notation "SourceBits" => prodBitEncoding PinnedBits ChartBits
local notation "ResultBits" => optionBitEncoding RowBits

/-- Pin the letter at the requested physical chart index, preserving the
original pins. An absent coordinate has no result. -/
def addressedCornerWitnessAtProgram : Program (Source × (ℕ × D)) (Option (List D))
    (prodBitEncoding SourceBits KeyBits) ResultBits := by
  let input := prodBitEncoding SourceBits KeyBits
  let source := projectFirst SourceBits KeyBits
  let key := projectSecond SourceBits KeyBits
  let chart := (projectSecond PinnedBits ChartBits).comp source
  let pinned := (projectFirst PinnedBits ChartBits).comp source
  let instructions := (projectFirst contextBits PinsBits).comp pinned
  let old_pins := (projectSecond contextBits PinsBits).comp pinned
  let index := (projectFirst natBitEncoding valueBits).comp key
  let letter := (projectSecond natBitEncoding valueBits).comp key
  let available := (selectOptionalFramedList cornerAddressBits).comp (index.fanout chart)
  let address := (optionGetD cornerAddressBits (0, 0)).comp available
  let node := (projectFirst natBitEncoding natBitEncoding).comp address
  let slot := (projectSecond natBitEncoding natBitEncoding).comp address
  let fresh := node.fanout (slot.fanout letter)
  let pins := (consFramedList PinBits).comp (fresh.fanout old_pins)
  let witness := Program.comp search ((instructions.fanout pins).fanout chart)
  let valid := (optionIsSome cornerAddressBits).comp available
  exact (selectByBool ResultBits).comp (valid.fanout (witness.fanout (constant input ResultBits none)))

end AddressedWitness

variable {Local Leaf Unary Binary : Type} {slots d : ℕ}
variable [DecidableEq Local] [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d))
variable (F : ExactFieldPresentation) (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) {width : ℕ}
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)
variable (alphabet : List (Fin d)) (fallback : Fin d)

local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "InstructionsBits" => listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)
local notation "ValueBits" => finBitEncoding d
local notation "PinBits" => cornerPinBits ValueBits
local notation "PinsBits" => listBitEncoding PinBits
local notation "PinnedBits" => prodBitEncoding InstructionsBits PinsBits
local notation "RowBits" => listBitEncoding ValueBits
local notation "KeyBits" => prodBitEncoding natBitEncoding ValueBits
local notation "ChartBits" => listBitEncoding cornerAddressBits
local notation "Source" => (List Instruction × List (CornerPin (Fin d))) × List CornerAddress
local notation "SourceBits" => prodBitEncoding PinnedBits ChartBits
local notation "ResultBits" => optionBitEncoding RowBits
local notation "ChartWitness" => cornerChartWitnessProgram decode F ValueBits localBits leafBits unaryBits binaryBits
  tables root alphabet fallback

/-- Pin the letter at the requested physical chart index, preserving the
original pins. An absent coordinate has no result. -/
def cornerWitnessAtProgram : Program (Source × (ℕ × Fin d)) (Option (List (Fin d)))
    (prodBitEncoding SourceBits KeyBits) ResultBits :=
  addressedCornerWitnessAtProgram InstructionsBits ValueBits ChartWitness

/-- Print canonical physical Cai–Chen query keys, short rows and a base row. -/
def cornerWitnessTableProgram : Program Source
    ((List (ℕ × Fin d) × List (List (Fin d))) × Option (List (Fin d))) SourceBits
    (prodBitEncoding (prodBitEncoding (listBitEncoding KeyBits) (listBitEncoding RowBits)) ResultBits) := by
  let chart := projectSecond PinnedBits ChartBits
  let markers := (mapFramedList (constant cornerAddressBits unitBitEncoding ())).comp chart
  let keys := (malTsevWitnessPhysicalKeysProgram d).comp markers
  let client := (optionGetD RowBits []).comp
    (cornerWitnessAtProgram decode F localBits leafBits unaryBits binaryBits tables root alphabet fallback)
  let rows := (retainedWordRow client).comp ((Program.identity SourceBits).fanout keys)
  exact (keys.fanout rows).fanout ChartWitness

end SymPlGH.Record
