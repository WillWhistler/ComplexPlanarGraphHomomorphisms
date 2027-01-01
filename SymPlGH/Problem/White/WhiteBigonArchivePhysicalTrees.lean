module

public import SymPlGH.Problem.White.WhiteBigonArchiveLayerPostorder
public import SymPlGH.Problem.ArchivedHostPhysicalTrees

/-!
# Place the complete sequence of archived white-bigon layers

Each saved tree belongs to the physical owner at its raw table
address. The original live factors are reused in their measured
order, and the fresh argument is the whole preceding layer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Record.BoundHostSlot SymPlGH.Complexity.Structured

abbrev N_whiteBigonArchivePhysicalTrees := natBitEncoding
abbrev WhiteBigonArchivePhysicalTrees.Tape := listBitEncoding archivedHostLocalInstructionBits
open WhiteBigonArchivePhysicalTrees

variable {Context Strip : Type} (ctx : BitEncoding Context) (stripBits : BitEncoding Strip)
  (readOld : Program (Context × BoundHostSlot) (List ArchivedHostLocalInstruction)
    (prodBitEncoding ctx boundHostSlotBits) Tape)
  (word address : Program Strip ℕ stripBits N_whiteBigonArchivePhysicalTrees)

/-- Each layer wraps the actual preceding passage, when there
is one, and keeps its other measured factors on their slots. -/
def whiteBigonPlacedArchiveLayer (allocation : WhiteBigonArchiveAllocation)
    (recipe : WhiteBigonHostRecipe BoundHostSlot Strip) (original : BoundHostSlot → SavedHostTree)
    (i : Fin recipe.2.2.length) : SavedHostTree :=
  whiteBigonArchivedLayerTree stripBits address
    (whiteBigonArchivedLayer stripBits word allocation
      (recipe.2.1.1 ++ recipe.1.1 :: recipe.2.1.2) i.val recipe.2.2[i.val]) (fun slot =>
      if previous : 0 < i.val ∧ slot = passage (allocation.1.2+(i.val-1)) then
        whiteBigonPlacedArchiveLayer allocation recipe original ⟨i.val-1,by omega⟩
      else original slot)
termination_by i.val
decreasing_by exact Nat.sub_lt previous.1 Nat.one_pos

/-- Keep prior physical owner trees at their original indices
and assign the newly allocated white-bigon trees in order. -/
def whiteBigonPlacedArchiveOwners (allocation : WhiteBigonArchiveAllocation)
    (recipe : WhiteBigonHostRecipe BoundHostSlot Strip) (original : BoundHostSlot → SavedHostTree)
    (old : ℕ → SavedHostTree) (i : ℕ) : SavedHostTree :=
  if i < allocation.1.1 then old i
  else if atLayer : i-allocation.1.1 < recipe.2.2.length then
    whiteBigonPlacedArchiveLayer stripBits word address allocation recipe original ⟨i-allocation.1.1,atLayer⟩
  else old i

attribute [local irreducible] whiteBigonPlacedArchiveOwners

end SymPlGH.Record
