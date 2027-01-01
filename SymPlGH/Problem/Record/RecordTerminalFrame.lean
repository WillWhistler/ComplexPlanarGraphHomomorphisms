module

public import SymPlGH.Problem.Record.RecordCornerWitnessTable
public import SymPlGH.Problem.CaiChen.CaiChenBasePhysicalSourceProgram
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# A corner witness frame for the terminal marginal

Full assignment witnesses are printed from the actual corner order.
They retain the base witness, including on an empty chart. Dropping
the last coordinate produces a frame for the nonzero suffix-zero rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open PlanarCounting.Statement

section AddressedFrame

variable {Context : Type} {d : ℕ} (contextBits : BitEncoding Context)
variable (search : Program ((Context × List (CornerPin (Fin d))) × List CornerAddress) (Option (List (Fin d)))
  (prodBitEncoding (prodBitEncoding contextBits (listBitEncoding (cornerPinBits (finBitEncoding d))))
    (listBitEncoding cornerAddressBits)) (optionBitEncoding (listBitEncoding (finBitEncoding d))))

local notation "PinnedBits" => prodBitEncoding contextBits (listBitEncoding (cornerPinBits (finBitEncoding d)))
local notation "Source" => (Context × List (CornerPin (Fin d))) × List CornerAddress
local notation "SourceBits" => prodBitEncoding PinnedBits (listBitEncoding cornerAddressBits)
local notation "RowBits" => listBitEncoding (finBitEncoding d)
local notation "RowsBits" => listBitEncoding RowBits
local notation "FrameBits" => prodBitEncoding (listBitEncoding unitBitEncoding) RowsBits
local notation "At" => addressedCornerWitnessAtProgram contextBits (finBitEncoding d) search

/-- Keep the base and each defined coordinate query as actual frame rows. -/
def addressedCornerFullFrameProgram :
    Program Source (List Unit × List (List (Fin d))) SourceBits FrameBits :=
  let markers := (mapFramedList (constant cornerAddressBits unitBitEncoding ())).comp
    (projectSecond PinnedBits (listBitEncoding cornerAddressBits))
  let keys := (malTsevWitnessPhysicalKeysProgram d).comp markers
  let optional := (retainedWordRow At).comp ((Program.identity SourceBits).fanout keys)
  let rows := (compactOptionFramedList RowBits []).comp optional
  let base := (optionToFramedList RowBits []).comp search
  markers.fanout ((appendFramedList RowBits).comp (base.fanout rows))

end AddressedFrame

variable {Local Leaf Unary Binary : Type} {slots d width : ℕ}
variable [DecidableEq Local] [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d))
variable (F : ExactFieldPresentation) (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K) (alphabet : List (Fin d)) (fallback : Fin d)

local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "Pin" => CornerPin (Fin d)
local notation "Source" => (List Instruction × List Pin) × List CornerAddress
local notation "PinnedBits" => prodBitEncoding
  (listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits))
  (listBitEncoding (cornerPinBits (finBitEncoding d)))
local notation "SourceBits" => prodBitEncoding PinnedBits (listBitEncoding cornerAddressBits)
local notation "RowBits" => listBitEncoding (finBitEncoding d)
local notation "RowsBits" => listBitEncoding RowBits
local notation "MarkersBits" => listBitEncoding unitBitEncoding
local notation "FrameBits" => prodBitEncoding MarkersBits RowsBits
local notation "AtCorner" => cornerWitnessAtProgram decode F localBits leafBits unaryBits binaryBits
  tables root alphabet fallback
local notation "BaseWitness" => cornerChartWitnessProgram decode F (finBitEncoding d)
  localBits leafBits unaryBits binaryBits tables root alphabet fallback

/-- Keep the base and each defined coordinate query as actual frame rows. -/
def cornerFullFrameSourceProgram :
    Program Source (List Unit × List (List (Fin d))) SourceBits FrameBits :=
  addressedCornerFullFrameProgram
    (listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)) BaseWitness

variable (tree : FixedRecordTree Local Leaf Unary Binary)
variable (pins : List (CornerPin (Fin d))) (chart : List CornerAddress)

local notation "Relation" => CornerChartSupport decode tables root alphabet tree pins chart
local notation "RawSource" => ((tree.postorder, pins), chart)
local notation "Full" => Program.run (cornerFullFrameSourceProgram decode F localBits leafBits unaryBits binaryBits
  tables root alphabet fallback) RawSource
local notation "Typed" => cornerChartMalTsevWitnessTable decode F localBits leafBits unaryBits binaryBits
  tables root alphabet fallback tree pins chart

section FixedLanguageRuntime

open SymPlGH.Problem SymPlGH.Problem.CSP SymPlGH.Problem.CaiChen

end FixedLanguageRuntime

end SymPlGH.Record
