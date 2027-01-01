module

public import SymPlGH.Problem.White.WhiteBigonRetainedProjectors
public import SymPlGH.Problem.LayeredHostWordProgram

/-!
# Write the two live corner coefficients as literal host instructions

A grouped white-bigon move archives the middle layer and retains
one visit to it from the joined host. The left projector is inside
the new saved layer. The right projector is printed outside that
layer at the retained original corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A token of a projected host tape, a record instruction over projected leaves. -/
abbrev ProjectedHostToken := FixedRecordInstruction Unit (Option ProjectedHostLeaf) ℕ Unit
/-- A local instruction of a projected host: a token or a port number. -/
abbrev ProjectedHostLocalInstruction := ProjectedHostToken ⊕ ℕ
/-- The bit encoding of `LiveHostProjectorMark`, as pairs of `boolBitEncoding` and
    `natBitEncoding`. -/
abbrev liveHostProjectorMarkBits : BitEncoding LiveHostProjectorMark := prodBitEncoding boolBitEncoding natBitEncoding
/-- The bit encoding of `ProjectedHostLeaf`, as the sum of `archivedHostFringeBits` and
    `liveHostProjectorMarkBits`. -/
abbrev projectedHostLeafBits : BitEncoding ProjectedHostLeaf :=
    sumBitEncoding archivedHostFringeBits liveHostProjectorMarkBits
/-- The bit encoding of projected host tokens. -/
abbrev projectedHostTokenBits := layeredHostInstructionBits projectedHostLeafBits
/-- The bit encoding of the sum of `projectedHostTokenBits` and `natBitEncoding`. -/
abbrev projectedHostLocalInstructionBits := sumBitEncoding projectedHostTokenBits natBitEncoding

abbrev N_whiteBigonProjectedInstructions := natBitEncoding
private abbrev Mark := liveHostProjectorMarkBits
private abbrev Leaf := projectedHostLeafBits
private abbrev Token := projectedHostTokenBits
abbrev WhiteBigonProjectedInstructions.Inst := projectedHostLocalInstructionBits
open WhiteBigonProjectedInstructions
abbrev WhiteBigonProjectedInstructions.Tape := listBitEncoding Inst
private abbrev Choices := listBitEncoding unitBitEncoding
private abbrev LeafToken := prodBitEncoding (optionBitEncoding Leaf) Choices
private abbrev OpToken := sumBitEncoding (prodBitEncoding N_whiteBigonProjectedInstructions Choices) (prodBitEncoding unitBitEncoding Choices)

private abbrev unitToken : ProjectedHostLocalInstruction := .inl (.inl (none,[]))
private abbrev mulToken : ProjectedHostLocalInstruction := .inl (.inr (.inr ((),[])))

private def cornerTokenProgram (side : Bool) : Program ℕ ProjectedHostLocalInstruction N_whiteBigonProjectedInstructions Inst := by
  let mark := (constant N_whiteBigonProjectedInstructions boolBitEncoding side).fanout (Program.identity N_whiteBigonProjectedInstructions)
  let leaf := (optionSome Leaf).comp ((sumInr archivedHostFringeBits Mark).comp mark)
  exact (sumInl Token N_whiteBigonProjectedInstructions).comp ((sumInl LeafToken OpToken).comp (leaf.fanout (constant N_whiteBigonProjectedInstructions Choices [])))

/-- A recipe writes the archived layer and the corresponding
live row with a single reference to its new owner index. -/
abbrev WhiteBigonProjectedRowInput (Context : Type) :=
  (Context × (ℕ × ℕ)) × ((ℕ × ℕ) × ((List BoundHostSlot × List BoundHostSlot) ×
      (List BoundHostSlot × List BoundHostSlot)))

abbrev Pair_whiteBigonProjectedInstructions := prodBitEncoding N_whiteBigonProjectedInstructions N_whiteBigonProjectedInstructions
abbrev WhiteBigonProjectedInstructions.Slot := boundHostSlotBits
abbrev Row_whiteBigonProjectedInstructions := listBitEncoding Slot
abbrev Intervals := prodBitEncoding Row_whiteBigonProjectedInstructions Row_whiteBigonProjectedInstructions
abbrev WhiteBigonProjectedInstructions.Both := prodBitEncoding Intervals Intervals
abbrev WhiteBigonProjectedInstructions.Carry := prodBitEncoding Pair_whiteBigonProjectedInstructions Both

private def projectedProductTailProgram : Program (List BoundHostSlot × List BoundHostSlot)
    (List ProjectedHostLocalInstruction) Intervals Tape := by
  let visits := (mapFramedList (constant Slot Inst mulToken)).comp (appendFramedList Slot)
  exact (appendFramedList Inst).comp ((constant Intervals Tape [unitToken,mulToken]).fanout visits)

variable {Context : Type} (ctx : BitEncoding Context)
  (readOld : Program (Context × BoundHostSlot) (List ProjectedHostLocalInstruction) (prodBitEncoding ctx Slot) Tape)

/-- The bit encoding of `WhiteBigonProjectedRowInput Context`. -/
abbrev whiteBigonProjectedRowInputBits : BitEncoding (WhiteBigonProjectedRowInput Context) :=
  prodBitEncoding (prodBitEncoding ctx Pair_whiteBigonProjectedInstructions) Carry

local notation "Header" => prodBitEncoding ctx Pair_whiteBigonProjectedInstructions
local notation "Input" => whiteBigonProjectedRowInputBits ctx

private def projectedProductTapeProgram (side : Bool) : Program
    ((Context × ℕ) × (List BoundHostSlot × List BoundHostSlot)) (List ProjectedHostLocalInstruction)
    (prodBitEncoding (prodBitEncoding ctx N_whiteBigonProjectedInstructions) Intervals) Tape := by
  let first := projectFirst (prodBitEncoding ctx N_whiteBigonProjectedInstructions) Intervals
  let context := (projectFirst ctx N_whiteBigonProjectedInstructions).comp first
  let flag := (projectSecond ctx N_whiteBigonProjectedInstructions).comp first
  let intervals := projectSecond (prodBitEncoding ctx N_whiteBigonProjectedInstructions) Intervals
  let before := (projectFirst Row_whiteBigonProjectedInstructions Row_whiteBigonProjectedInstructions).comp intervals
  let after := (projectSecond Row_whiteBigonProjectedInstructions Row_whiteBigonProjectedInstructions).comp intervals
  let read := (flattenFramedList Inst).comp (retainedWordRow readOld)
  let left := read.comp (context.fanout before)
  let right := read.comp (context.fanout after)
  let leaf := (singletonFramedList Inst).comp ((cornerTokenProgram side).comp flag)
  let stop := projectedProductTailProgram.comp intervals
  let append := appendFramedList Inst
  exact append.comp (left.fanout (append.comp (leaf.fanout (append.comp (right.fanout stop)))))

/-- The projected postorder still resolves each owner reference
at its unchanged chronological index. -/
def readProjectedHostInstruction (owner : ℕ → List ProjectedHostToken) :
    ProjectedHostLocalInstruction → List ProjectedHostToken
  | .inl token => [token]
  | .inr i => owner i

end SymPlGH.Record
