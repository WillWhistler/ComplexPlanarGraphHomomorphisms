module

public import SymPlGH.Problem.AddressedFaceRecord
public import SymPlGH.Problem.AddressedSharedRecord
public import SymPlGH.Problem.OccurrenceRosterCompiler

/-!
# Compiling a stencil path to a record tree

The initial message is a leaf. Subsequent stencils act in the
displayed path order as unary nodes. The occurrence word records
one postorder address for each actual control slot, followed by
the label used at that slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Local Tag : Type}

/-- The path word is in the order in which the unary stencils
act, from the initial message to the final root read. -/
def stencilPathTree (seed choices : List Local) (rows : List (AddressedFaceStencil Tag)) :
    FixedRecordTree Local Unit Tag Unit :=
  rows.foldl (fun tree row => .unary row.1 choices tree) (.leaf () seed)

/-- Number each slot by its actual node position, leaving node zero
for the initial message. -/
def stencilPathOccurrences (rows : List (AddressedFaceStencil Tag)) : List LabelOccurrence :=
  (rows.mapIdx (fun i row => row.2.mapIdx (fun slot label => ((i + 1, slot), label)))).flatten

variable (tagBits : BitEncoding Tag) (localBits : BitEncoding Local)
variable (seed choices : List Local)

local notation "N" => natBitEncoding
local notation "LN" => listBitEncoding N
local notation "R" => addressedFaceStencilBits tagBits
local notation "Rows" => listBitEncoding R
local notation "Token" => FixedRecordInstruction Local Unit Tag Unit
local notation "I" => fixedRecordInstructionBits localBits unitBitEncoding tagBits unitBitEncoding
local notation "O" => labelOccurrenceBits

def stencilPathTokensProgram : Program (List (AddressedFaceStencil Tag)) (List Token) Rows
    (listBitEncoding I) := by
  let C := listBitEncoding localBits
  let left := prodBitEncoding unitBitEncoding C
  let middle := prodBitEncoding tagBits C
  let first : Program (List (AddressedFaceStencil Tag)) (List Token) Rows (listBitEncoding I) :=
    constant Rows (listBitEncoding I) [.inl ((), seed)]
  let unary := (sumInr left (sumBitEncoding middle left)).comp
    ((sumInl middle left).comp ((projectFirst tagBits LN).fanout (constant R C choices)))
  exact (appendFramedList I).comp (first.fanout (mapFramedList unary))

def pathOccurrenceSlotProgram : Program (ℕ × (ℕ × ℕ)) LabelOccurrence
    (prodBitEncoding N (prodBitEncoding N N)) O :=
  let part := projectSecond N (prodBitEncoding N N)
  let address := (projectFirst N (prodBitEncoding N N)).fanout ((projectFirst N N).comp part)
  address.fanout ((projectSecond N N).comp part)

def pathOccurrenceRowProgram : Program (ℕ × AddressedFaceStencil Tag) (List LabelOccurrence)
    (prodBitEncoding N R) (listBitEncoding O) :=
  let node := successor.comp (projectFirst N R)
  let addresses := (projectSecond tagBits LN).comp (projectSecond N R)
  let slots := (enumerateFramedList N).comp addresses
  (retainedWordRow pathOccurrenceSlotProgram).comp (node.fanout slots)

/-- The polynomial-time program sending `rows` to `stencilPathOccurrences rows`. -/
def stencilPathOccurrencesProgram : Program (List (AddressedFaceStencil Tag)) (List LabelOccurrence)
      Rows (listBitEncoding O) :=
  (flattenFramedList O).comp ((mapFramedList (pathOccurrenceRowProgram tagBits)).comp (enumerateFramedList R))

variable (d : ℕ)

local notation "Source" => AddressedSharedRecord Local Unit Tag Unit d
local notation "SourceBits" => addressedSharedRecordBits localBits unitBitEncoding tagBits unitBitEncoding d

/-- Print the postorder stencil tree and the representative-first
chart, with no pins other than those specified by an assignment. -/
def stencilPathRecordProgram : Program (List (AddressedFaceStencil Tag)) Source Rows SourceBits := by
  let tokens := stencilPathTokensProgram tagBits localBits seed choices
  let pins := listBitEncoding (cornerPinBits (finBitEncoding d))
  let original := tokens.fanout (constant Rows pins [])
  let roster := occurrenceRosterProgram.comp (stencilPathOccurrencesProgram tagBits)
  let metadata := prodBitEncoding natBitEncoding LN
  exact (associateLeftProduct (prodBitEncoding (listBitEncoding I) pins)
    (listBitEncoding cornerAddressBits) metadata).comp (original.fanout roster)

end SymPlGH.Record
