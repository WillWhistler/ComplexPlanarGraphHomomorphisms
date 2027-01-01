module

public import SymPlGH.Problem.BoundHostDirectory
public import SymPlGH.Problem.White.WhiteBigonHostRecipe
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Natural

/-!
# Allocate the literal unary layers of a merged white-bigon host

Each layer holds its original left and right intervals, its
ordered argument, and its exact strip. After the first layer,
the argument is the preceding allocated passage slot.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- An archived unary layer of a white bigon: its passage binding and its slot rows. -/
abbrev WhiteBigonArchivedLayer (Strip : Type) :=
  HostPassageBinding × (List BoundHostSlot × List BoundHostSlot) × (List BoundHostSlot × Strip)

/-- The allocation of a white bigon archive: two pairs of handles. -/
abbrev WhiteBigonArchiveAllocation := (ℕ × ℕ) × (ℕ × ℕ)

abbrev N_whiteBigonArchivedLayers := natBitEncoding
abbrev Pair_whiteBigonArchivedLayers := prodBitEncoding N_whiteBigonArchivedLayers N_whiteBigonArchivedLayers
abbrev WhiteBigonArchivedLayers.Alloc := prodBitEncoding Pair_whiteBigonArchivedLayers Pair_whiteBigonArchivedLayers
open WhiteBigonArchivedLayers
abbrev WhiteBigonArchivedLayers.Slot := boundHostSlotBits
abbrev Row_whiteBigonArchivedLayers := boundHostWordBits
abbrev WhiteBigonArchivedLayers.Ends := prodBitEncoding Slot Slot
abbrev WhiteBigonArchivedLayers.Sides := prodBitEncoding Row_whiteBigonArchivedLayers Row_whiteBigonArchivedLayers

variable {Strip : Type} (stripBits : BitEncoding Strip)
  (word : Program Strip ℕ stripBits N_whiteBigonArchivedLayers)

/-- The bit encoding of `WhiteBigonArchivedLayer Strip`. -/
abbrev whiteBigonArchivedLayerBits : BitEncoding (WhiteBigonArchivedLayer Strip) :=
  prodBitEncoding hostPassageBindingBits (prodBitEncoding Sides (prodBitEncoding Row_whiteBigonArchivedLayers stripBits))

local notation "LayerInput" => prodBitEncoding Sides stripBits
local notation "Keep" => prodBitEncoding Alloc Row_whiteBigonArchivedLayers
local notation "Entry" => prodBitEncoding Keep (prodBitEncoding N_whiteBigonArchivedLayers LayerInput)
local notation "Recipe" => whiteBigonHostRecipeBits Slot stripBits
local notation "Layer" => whiteBigonArchivedLayerBits stripBits

/-- The physical argument contains the first old product or the
most recent archived layer. The new strip acts on that argument
before the two untouched outside intervals are multiplied. -/
def whiteBigonArchivedLayer (allocation : WhiteBigonArchiveAllocation) (base : List BoundHostSlot)
    (index : ℕ) (layer : (List BoundHostSlot × List BoundHostSlot) × Strip) : WhiteBigonArchivedLayer Strip :=
  (((allocation.1.1+index,word.run layer.2),false,allocation.2),layer.1,
    (if index = 0 then base else [passage (allocation.1.2+(index-1))]),layer.2)

def whiteBigonArchivedLayerProgram :
    Program ((WhiteBigonArchiveAllocation × List BoundHostSlot) × (ℕ × ((List BoundHostSlot × List BoundHostSlot) × Strip)))
      (WhiteBigonArchivedLayer Strip) Entry Layer := by
  let retained := projectFirst Keep (prodBitEncoding N_whiteBigonArchivedLayers LayerInput)
  let allocation := (projectFirst Alloc Row_whiteBigonArchivedLayers).comp retained
  let bases := (projectFirst Pair_whiteBigonArchivedLayers Pair_whiteBigonArchivedLayers).comp allocation
  let owner := (projectFirst N_whiteBigonArchivedLayers N_whiteBigonArchivedLayers).comp bases
  let occurrence := (projectSecond N_whiteBigonArchivedLayers N_whiteBigonArchivedLayers).comp bases
  let flags := (projectSecond Pair_whiteBigonArchivedLayers Pair_whiteBigonArchivedLayers).comp allocation
  let current := projectSecond Keep (prodBitEncoding N_whiteBigonArchivedLayers LayerInput)
  let index := (projectFirst N_whiteBigonArchivedLayers LayerInput).comp current
  let inputLayer := (projectSecond N_whiteBigonArchivedLayers LayerInput).comp current
  let strip := (projectSecond Sides stripBits).comp inputLayer
  let outside := (projectFirst Sides stripBits).comp inputLayer
  let row := add.comp (owner.fanout index)
  let payload := (row.fanout (word.comp strip)).fanout ((constant Entry boolBitEncoding false).fanout flags)
  let earlier := add.comp (occurrence.fanout (subtract.comp (index.fanout (constant Entry N_whiteBigonArchivedLayers 1))))
  let reference := (sumInr checkerboardSocketPairBits (sumBitEncoding N_whiteBigonArchivedLayers N_whiteBigonArchivedLayers)).comp ((sumInr N_whiteBigonArchivedLayers N_whiteBigonArchivedLayers).comp earlier)
  let initial := (projectSecond Alloc Row_whiteBigonArchivedLayers).comp retained
  let begin := equal.comp (index.fanout (constant Entry N_whiteBigonArchivedLayers 0))
  let argument := (selectByBool Row_whiteBigonArchivedLayers).comp (begin.fanout (initial.fanout ((singletonFramedList Slot).comp reference)))
  exact payload.fanout (outside.fanout (argument.fanout strip))

/-- Read and allocate all native strips in their printed order.
The two base intervals keep the actual retained left corner. -/
def whiteBigonArchivedLayersProgram :
    Program (WhiteBigonArchiveAllocation × WhiteBigonHostRecipe BoundHostSlot Strip)
      (List (WhiteBigonArchivedLayer Strip)) (prodBitEncoding Alloc Recipe) (listBitEncoding Layer) := by
  let allocation := projectFirst Alloc Recipe
  let recipe := projectSecond Alloc Recipe
  let ends := (projectFirst Ends (prodBitEncoding Sides (listBitEncoding LayerInput))).comp recipe
  let p := (projectFirst Slot Slot).comp ends
  let payload := (projectSecond Ends (prodBitEncoding Sides (listBitEncoding LayerInput))).comp recipe
  let base := (projectFirst Sides (listBitEncoding LayerInput)).comp payload
  let before := (projectFirst Row_whiteBigonArchivedLayers Row_whiteBigonArchivedLayers).comp base
  let after := (projectSecond Row_whiteBigonArchivedLayers Row_whiteBigonArchivedLayers).comp base
  let centre := (appendFramedList Slot).comp (((singletonFramedList Slot).comp p).fanout after)
  let initial := (appendFramedList Slot).comp (before.fanout centre)
  let layers := (projectSecond Sides (listBitEncoding LayerInput)).comp payload
  exact (indexedRetainedWordRow (whiteBigonArchivedLayerProgram stripBits word)).comp
    ((allocation.fanout initial).fanout layers)

end SymPlGH.Record
