module

public import SymPlGH.Problem.AddressedTreeRecordWitness
public import SymPlGH.Problem.Record.RecordOccurrenceLabels

/-!
# Exact entries and witnesses of a shared-label record

Complete queries repeat the logical assignment in the occurrence
chart. The witness program first frames the supported independent
occurrences, inserts all equality ties, and projects to the logical
prefix. The independent support must be preserved by the common
Mal'tsev operation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured PlanarCounting.Statement
open SymPlGH.Problem.CaiChen

variable {Local Leaf Unary Binary : Type} {slots d width : ℕ}

/-- A physical occurrence chart, logical arity and representative word. -/
abbrev AddressedSharedRecord (Local Leaf Unary Binary : Type) (d : ℕ) :=
  AddressedTreeRecord Local Leaf Unary Binary d × (ℕ × List ℕ)

/-- The bit encoding of `AddressedSharedRecord Local Leaf Unary Binary d`. -/
abbrev addressedSharedRecordBits (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
    (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) (d : ℕ) :
    BitEncoding (AddressedSharedRecord Local Leaf Unary Binary d) :=
  prodBitEncoding (addressedTreeRecordBits localBits leafBits unaryBits binaryBits d)
    (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

variable [DecidableEq Local] [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d))
variable (F : ExactFieldPresentation) (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K) (fallback : Fin d)

local notation "Source" => AddressedSharedRecord Local Leaf Unary Binary d
local notation "SourceBits" => addressedSharedRecordBits localBits leafBits unaryBits binaryBits d
local notation "TreeBits" => addressedTreeRecordBits localBits leafBits unaryBits binaryBits d
local notation "Indices" => listBitEncoding natBitEncoding
local notation "Metadata" => prodBitEncoding natBitEncoding Indices
local notation "Word" => listBitEncoding (finBitEncoding d)
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "Frame" => physicalTypeSearchSourceEncoding d
local notation "Reader" => addressedTreeRecordEntryProgram decode F localBits leafBits unaryBits binaryBits tables root fallback
local notation "Printer" => addressedTreeRecordWitnessProgram decode F localBits leafBits unaryBits binaryBits tables root fallback

/-- Read the same value at each occurrence of a single logical variable. -/
def addressedSharedRecordEntryProgram :
    Program (RecordEntryQuery Source d) F.K (recordEntryQueryBits SourceBits) E := by
  let source := projectFirst SourceBits Word
  let chart := (projectFirst TreeBits Metadata).comp source
  let metadata := (projectSecond TreeBits Metadata).comp source
  let labels := (projectSecond natBitEncoding Indices).comp metadata
  let assignment := projectSecond SourceBits Word
  let expanded := (replayOccurrenceLabelsProgram fallback).comp (assignment.fanout labels)
  exact (Reader).comp (chart.fanout expanded)

variable (op : Fin d → Fin d → Fin d → Fin d)

/-- Apply equality ties before projecting the support to its logical prefix. -/
def addressedSharedRecordWitnessProgram :
    Program Source (List Unit × List (List (Fin d))) SourceBits Frame := by
  let independent := (Printer).comp (projectFirst TreeBits Metadata)
  let metadata := projectSecond TreeBits Metadata
  let labels := (projectSecond natBitEncoding Indices).comp metadata
  let ties := (enumerateFramedList natBitEncoding).comp labels
  let tied := (recordSharedLabelFrameProgram d fallback op).comp (independent.fanout ties)
  let count := (projectFirst natBitEncoding Indices).comp metadata
  exact recordLogicalPrefixFrameProgram.comp (count.fanout tied)

local notation "SharedEntry" =>
  addressedSharedRecordEntryProgram decode F localBits leafBits unaryBits binaryBits tables root fallback
local notation "SharedWitness" =>
  addressedSharedRecordWitnessProgram decode F localBits leafBits unaryBits binaryBits tables root fallback op

variable (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin (Fin d)))
variable (chart : List CornerAddress) {n : ℕ} {labels : List ℕ}

local notation "Raw" => ((tree.postorder, pins), chart)
local notation "Shared" => (Raw, (n, labels))
local notation "Support" => fun tuple : Fin chart.length → Fin d => Program.run Reader (Raw, List.ofFn tuple) ≠ 0

end SymPlGH.Record
