module

public import SymPlGH.Problem.White.WhiteBigonBoundHostState
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.List.Perm.Basic
public import SymPlGH.Problem.ArchivedHostPostorderProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Print a saved white-bigon strip as a unary postorder instruction

The physical slot tapes read the original ordered products.
The strip token is emitted after its argument and before the
outside products. Older owner references remain references.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.SavedHostTree

abbrev N_whiteBigonArchivedInstructions := natBitEncoding
abbrev WhiteBigonArchivedInstructions.Slot := boundHostSlotBits
open WhiteBigonArchivedInstructions
abbrev WhiteBigonArchivedInstructions.Slots := boundHostWordBits
abbrev WhiteBigonArchivedInstructions.Token := archivedHostTokenBits
abbrev WhiteBigonArchivedInstructions.Instr := archivedHostLocalInstructionBits
abbrev WhiteBigonArchivedInstructions.Tape := listBitEncoding Instr
abbrev WhiteBigonArchivedInstructions.Choice := listBitEncoding unitBitEncoding
abbrev WhiteBigonArchivedInstructions.Leaf := prodBitEncoding (optionBitEncoding archivedHostFringeBits) Choice
abbrev WhiteBigonArchivedInstructions.Unary := prodBitEncoding N_whiteBigonArchivedInstructions Choice
abbrev WhiteBigonArchivedInstructions.Binary := prodBitEncoding unitBitEncoding Choice
abbrev WhiteBigonArchivedInstructions.Sides := prodBitEncoding Slots Slots

abbrev emptyProductToken : ArchivedHostLocalInstruction := .inl (.inl (none,[]))
abbrev multiplicationToken : ArchivedHostLocalInstruction := .inl (.inr (.inr ((),[])))

def whiteBigonUnaryTokenProgram : Program ℕ ArchivedHostLocalInstruction N_whiteBigonArchivedInstructions Instr :=
  (sumInl Token N_whiteBigonArchivedInstructions).comp ((sumInr Leaf (sumBitEncoding Unary Binary)).comp ((sumInl Unary Binary).comp
    ((Program.identity N_whiteBigonArchivedInstructions).fanout (constant N_whiteBigonArchivedInstructions Choice []))))

variable {Context Strip : Type} (ctx : BitEncoding Context) (stripBits : BitEncoding Strip)
  (readSlot : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction) (prodBitEncoding ctx Slot) Tape)
  (address : Program Strip ℕ stripBits N_whiteBigonArchivedInstructions)

def whiteBigonSlotProductProgram :
    Program (Context × List BoundHostSlot) (List ArchivedHostLocalInstruction) (prodBitEncoding ctx Slots) Tape := by
  let input := prodBitEncoding ctx Slots
  let slots := projectSecond ctx Slots
  let body := (flattenFramedList Instr).comp (retainedWordRow readSlot)
  let times := (mapFramedList (constant Slot Instr multiplicationToken)).comp slots
  let stop := (singletonFramedList Instr).comp (constant input Instr emptyProductToken)
  let finish := (appendFramedList Instr).comp (stop.fanout times)
  exact (appendFramedList Instr).comp (body.fanout finish)

local notation "Layer" => whiteBigonArchivedLayerBits stripBits
local notation "Input" => prodBitEncoding ctx Layer

/-- Emit the saved syntax for `left * Γ(argument) * right`.
The unary instruction is written once at its literal strip address. -/
def whiteBigonArchivedLayerInstructionsProgram :
    Program (Context × WhiteBigonArchivedLayer Strip) (List ArchivedHostLocalInstruction) Input Tape := by
  let context := projectFirst ctx Layer
  let layer := projectSecond ctx Layer
  let compound := (projectSecond hostPassageBindingBits
      (prodBitEncoding Sides (prodBitEncoding Slots stripBits))).comp layer
  let sides := (projectFirst Sides (prodBitEncoding Slots stripBits)).comp compound
  let input := (projectSecond Sides (prodBitEncoding Slots stripBits)).comp compound
  let product := whiteBigonSlotProductProgram ctx readSlot
  let left := product.comp (context.fanout ((projectFirst Slots Slots).comp sides))
  let inner := product.comp (context.fanout ((projectFirst Slots stripBits).comp input))
  let right := product.comp (context.fanout ((projectSecond Slots Slots).comp sides))
  let strip := address.comp ((projectSecond Slots stripBits).comp input)
  let unary := (singletonFramedList Instr).comp (whiteBigonUnaryTokenProgram.comp strip)
  let binary := constant Input Tape [multiplicationToken]
  let append := appendFramedList Instr
  let opened := append.comp (inner.fanout unary)
  let leftProduct := append.comp ((append.comp (left.fanout opened)).fanout binary)
  exact append.comp ((append.comp (leftProduct.fanout right)).fanout binary)

attribute [local irreducible] whiteBigonSlotProductProgram

/-- Write the rows in exactly the order in which the physical
white-bigon compiler allocates their new archive addresses. -/
def whiteBigonArchivedInstructionsProgram :
    Program (Context × List (WhiteBigonArchivedLayer Strip)) (List (List ArchivedHostLocalInstruction))
      (prodBitEncoding ctx (listBitEncoding Layer)) (listBitEncoding Tape) :=
  retainedWordRow (whiteBigonArchivedLayerInstructionsProgram ctx stripBits readSlot address)

/-- The C-valued host tree of one saved layer. -/
def whiteBigonArchivedLayerTree (layer : WhiteBigonArchivedLayer Strip) (tree : BoundHostSlot → SavedHostTree) :
    SavedHostTree :=
  let product (sites : List BoundHostSlot) := orderedProduct (sites.map tree)
  .binary () [] (.binary () [] (product layer.2.1.1)
    (.unary (address.run layer.2.2.2) [] (product layer.2.2.1))) (product layer.2.1.2)

end SymPlGH.Record
