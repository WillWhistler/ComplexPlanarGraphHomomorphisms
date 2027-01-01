module

public import SymPlGH.Problem.White.WhiteBigonParallelMeasuredTrace
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Store the nested host recipe of the paid white-bigon move

The retained left corner is the initial host. Each paid strip wraps
the previous host with its two adjacent saved intervals. The final
read closes at the retained right corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The nested host recipe of a white-bigon move: the two end slots, the slot rows of the two
    sides, and the strips with their slot rows. -/
abbrev WhiteBigonHostRecipe (Slot Strip : Type) :=
  (Slot × Slot) × ((List Slot × List Slot) × List ((List Slot × List Slot) × Strip))

variable {Slot Strip : Type} (slotBits : BitEncoding Slot) (stripBits : BitEncoding Strip)

abbrev N_whiteBigonHostRecipe := natBitEncoding
local notation "Word" => listBitEncoding slotBits
local notation "Spans" => listBitEncoding Word
local notation "Pair" => prodBitEncoding Spans Spans
local notation "Layer" => prodBitEncoding (prodBitEncoding Word Word) stripBits
local notation "Ends" => prodBitEncoding slotBits slotBits

/-- The bit encoding of `WhiteBigonHostRecipe Slot Strip`. -/
abbrev whiteBigonHostRecipeBits : BitEncoding (WhiteBigonHostRecipe Slot Strip) :=
  prodBitEncoding Ends (prodBitEncoding (prodBitEncoding Word Word) (listBitEncoding Layer))

def whiteBigonHostLayerProgram :
    Program ((List (List Slot) × List (List Slot)) × (ℕ × Strip)) ((List Slot × List Slot) × Strip)
      (prodBitEncoding Pair (prodBitEncoding N_whiteBigonHostRecipe stripBits)) Layer := by
  let intervals := projectFirst Pair (prodBitEncoding N_whiteBigonHostRecipe stripBits)
  let operand := projectSecond Pair (prodBitEncoding N_whiteBigonHostRecipe stripBits)
  let i := successor.comp ((projectFirst N_whiteBigonHostRecipe stripBits).comp operand)
  let own := (projectSecond N_whiteBigonHostRecipe stripBits).comp operand
  let left := (projectFirst Spans Spans).comp intervals
  let right := (projectSecond Spans Spans).comp intervals
  let fetch := selectFramedListGetD Word []
  exact ((fetch.comp (i.fanout left)).fanout (fetch.comp (i.fanout right))).fanout own

/-- Store the same selected strip handles in their paid order.
Only the sequence of the left intervals is reversed. -/
def whiteBigonHostRecipeProgram : Program
    ((Slot × Slot) × ((List (List Slot) × List (List Slot)) × List Strip)) (WhiteBigonHostRecipe Slot Strip)
      (prodBitEncoding Ends (prodBitEncoding Pair (listBitEncoding stripBits))) (whiteBigonHostRecipeBits slotBits stripBits) := by
  let input := prodBitEncoding Ends (prodBitEncoding Pair (listBitEncoding stripBits))
  let ends := projectFirst Ends (prodBitEncoding Pair (listBitEncoding stripBits))
  let payload := projectSecond Ends (prodBitEncoding Pair (listBitEncoding stripBits))
  let intervals := (projectFirst Pair (listBitEncoding stripBits)).comp payload
  let left := (reverseFramedList Word).comp ((projectFirst Spans Spans).comp intervals)
  let right := (projectSecond Spans Spans).comp intervals
  let strips := (projectSecond Pair (listBitEncoding stripBits)).comp payload
  let zero := constant input N_whiteBigonHostRecipe 0
  let fetch := selectFramedListGetD Word []
  let first := (fetch.comp (zero.fanout left)).fanout (fetch.comp (zero.fanout right))
  let lays := (indexedRetainedWordRow (whiteBigonHostLayerProgram slotBits stripBits)).comp
    ((left.fanout right).fanout strips)
  exact ends.fanout (first.fanout lays)

end SymPlGH.Record
