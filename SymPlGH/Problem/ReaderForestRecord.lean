module

public import SymPlGH.Problem.StencilPathCompiler

/-!
# Shared-address records for a forest of reader stencils

Each tree supplies its numbered postorder stencils and the name read at
each active local slot. The writer inserts the unit and scalar product
nodes and numbers all slots in one record. Repeated names, including
occurrences in different trees, share one logical variable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Local Leaf Unary Binary : Type}

/-- A local stencil with one logical name for each displayed slot. -/
abbrev ReaderStencil (Local Leaf Unary Binary : Type) :=
  AddressedFaceStencil (FixedRecordInstruction Local Leaf Unary Binary)

/-- The postorder words of the individual trees in the forest. -/
abbrev ReaderForest (Local Leaf Unary Binary : Type) :=
  List (List (ReaderStencil Local Leaf Unary Binary))

/-- The bit encoding of `ReaderForest Local Leaf Unary Binary`. -/
abbrev readerForestBits (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
    (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) :
    BitEncoding (ReaderForest Local Leaf Unary Binary) :=
  listBitEncoding (listBitEncoding (addressedFaceStencilBits
    (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)))

variable (initial : Leaf) (multiply : Binary) (unitChoice productChoice : Local)

local notation "Stencil" => ReaderStencil Local Leaf Unary Binary
local notation "Forest" => ReaderForest Local Leaf Unary Binary

variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "I" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits
local notation "L" => listBitEncoding I
local notation "N" => natBitEncoding
local notation "LN" => listBitEncoding N
local notation "S" => addressedFaceStencilBits I
local notation "Rows" => listBitEncoding S
local notation "Input" => readerForestBits localBits leafBits unaryBits binaryBits

def readerForestRowsProgram : Program Forest (List Stencil) Input Rows :=
  let join : Stencil := (.inr (.inr (multiply, [productChoice])), [])
  let addJoin := (appendFramedList S).comp ((Program.identity Rows).fanout (constant Rows Rows [join]))
  (flattenFramedList S).comp (mapFramedList addJoin)

variable (d : ℕ)

/-- The polynomial-time writer for all the trees together, using
one chart and one representative for each repeated label. -/
def readerForestRecordProgram : Program Forest (AddressedSharedRecord Local Leaf Unary Binary d)
    Input (addressedSharedRecordBits localBits leafBits unaryBits binaryBits d) := by
  let pins := listBitEncoding (cornerPinBits (finBitEncoding d))
  let token := projectFirst I LN
  let first := constant Rows I (.inl (initial, [unitChoice]))
  let tokens := (consFramedList I).comp (first.fanout (mapFramedList token))
  let original := tokens.fanout (constant Rows pins [])
  let roster := occurrenceRosterProgram.comp (stencilPathOccurrencesProgram I)
  let record := (associateLeftProduct (prodBitEncoding L pins)
    (listBitEncoding cornerAddressBits) (prodBitEncoding N LN)).comp (original.fanout roster)
  exact record.comp (readerForestRowsProgram multiply productChoice localBits leafBits unaryBits binaryBits)

local notation "Compiler" => readerForestRecordProgram initial multiply unitChoice productChoice
  localBits leafBits unaryBits binaryBits d

end SymPlGH.Record
