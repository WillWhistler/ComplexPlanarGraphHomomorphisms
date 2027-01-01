module

public import SymPlGH.Problem.White.WhiteBigonArchivePhysicalTrees
public import SymPlGH.Problem.White.WhiteBigonHostRecipeValue

/-!
# Evaluate the saved white-bigon host in its exact layer order

The original middle interval contains its retained left corner.
Each registered unary map acts on the whole preceding interval.
The outer host retains its own right corner even when there are
no new strips.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree SymPlGH.TwoSorted SymPlGH.Complexity.Structured

variable {Strip : Type} (stripBits : BitEncoding Strip)
  (word address : Program Strip ℕ stripBits natBitEncoding)

variable {I : Type} [Fintype I] [DecidableEq I]
  (j : Bool → (I → ℂ) → Matrix I I ℂ)
  (strips : ℕ → ArchivedHostStrip (K := ℂ) j)
  (fringe : ArchivedHostFringe → I → ℂ)

local notation "M" => Matrix I I ℂ
local notation "Eval" => LayeredHostProduct.value strips (fun f : ArchivedHostFringe => Prod.fst (Prod.snd f)) fringe

private theorem productValue (rows : List SavedHostTree) :
    Eval (orderedProduct rows) = (rows.map Eval).prod := by
  induction rows with
  | nil => rfl
  | cons head tail before =>
    change Eval head * Eval (orderedProduct tail) = Eval head * (tail.map Eval).prod
    rw [before]

end SymPlGH.Record
