module

public import SymPlGH.Problem.AddressedTreeRecordEntry
public import SymPlGH.Problem.Record.RecordTerminalFrame
public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentState

/-!
# Full support witnesses for addressed record entries

The entry reader and the witness reader consume the same postorder
instructions, pins and ordered chart. The chart witness certifies
complete entries, before any marginal is formed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured PlanarCounting.Statement
open SymPlGH.Problem.CaiChen

variable {Local Leaf Unary Binary : Type} {slots d width : ℕ}
variable [DecidableEq Local] [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d))
variable (F : ExactFieldPresentation) (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K) (fallback : Fin d)

local notation "Source" => AddressedTreeRecord Local Leaf Unary Binary d
local notation "SourceBits" => addressedTreeRecordBits localBits leafBits unaryBits binaryBits d
local notation "Reader" => addressedTreeRecordEntryProgram decode F localBits leafBits unaryBits binaryBits tables root fallback

/-- The corner witness printer over the full padded domain. -/
def addressedTreeRecordWitnessProgram :
    Program Source (List Unit × List (List (Fin d))) SourceBits (physicalTypeSearchSourceEncoding d) :=
  cornerFullFrameSourceProgram decode F localBits leafBits unaryBits binaryBits tables root
    (List.finRange d) fallback

local notation "Witness" => addressedTreeRecordWitnessProgram decode F localBits leafBits unaryBits binaryBits tables root fallback

variable (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin (Fin d))) (chart : List CornerAddress)

local notation "Raw" => ((tree.postorder, pins), chart)
local notation "Word" => Program.run Witness Raw

end SymPlGH.Record
