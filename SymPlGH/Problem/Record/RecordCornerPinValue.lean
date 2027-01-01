module

public import SymPlGH.Problem.Record.RecordCornerPinProgram

/-!
# Exact root reads for a pinned record

A root roster consists of actual completions and spans their messages.
Reading the first nonzero root scalar therefore returns the scalar of
a permitted completion, with zero precisely when all permitted root
scalars vanish.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {width : ℕ} {Local : Type}
variable (F : ExactFieldPresentation) (localBits : BitEncoding Local)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)

local notation "P" => F.toValueCodecPresentation
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "M" => messageBits F width
local notation "W" => listBitEncoding localBits
local notation "Roster" => List (WitnessMessage F.K (List Local) width)
local notation "RosterBits" => listBitEncoding (witnessedMessageBits F W width)

/-- Equality on `(P).K` is decidable. -/
local instance recordValueDecidableEq : DecidableEq (P).K := Classical.decEq _

def firstNonzeroRootProgram : Program Roster F.K RosterBits E :=
  let values := mapFramedList ((rootReadProgram P root).comp (projectSecond W M))
  (selectFramedListGetD E 0).comp (((P).fieldFirstNonzeroIndexProgram.comp values).fanout values)

variable {Leaf Unary Binary D : Type} {slots : ℕ}
variable [DecidableEq Local] [DecidableEq D]
variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (valueBits : BitEncoding D) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option D)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)

local notation "Instruction" => FixedRecordInstruction Local Leaf Unary Binary
local notation "Instructions" => listBitEncoding (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)
local notation "Pins" => listBitEncoding (cornerPinBits valueBits)
local notation "SourceBits" => prodBitEncoding Instructions Pins

/-- The exact read is made from the same pinned roster as the
completion witness. The program accepts ordinary encoded words. -/
def fixedTableCornerPinValueProgram :
    Program (List Instruction × List (CornerPin D)) F.K SourceBits E :=
  let mask := cornerPinMasksProgram valueBits localBits leafBits unaryBits binaryBits decode
  let restricted := (maskFixedRecordProgram localBits leafBits unaryBits binaryBits).comp
    ((projectFirst Instructions Pins).fanout mask)
  (firstNonzeroRootProgram F localBits root).comp
    ((fixedTableRecordProgram F localBits leafBits unaryBits binaryBits tables).comp restricted)

variable (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin D))

local notation "Masked" => tree.cornerPinMask decode pins
local notation "Restricted" => tree.restrictChoices Masked
local notation "Read" => Program.run
  (fixedTableCornerPinValueProgram F localBits root valueBits leafBits unaryBits binaryBits decode tables)
  (tree.postorder, pins)
local notation "Rows" => Program.run (fixedTableRecordProgram F localBits leafBits unaryBits binaryBits tables)
  (FixedRecordTree.postorder Restricted)

end SymPlGH.Record
