module

public import SymPlGH.Core.OpenedPointActionBlocks

/-!
# Slot point actions on the opened carrier

The inverse code passage supplies a block for each code basis
state. The right action pairs that block with its slot projection
on the regular base.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C Y : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "D" => (Fin 1 → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural

/-- The slot projection on the regular base at a code basis point. -/
def physicalRegularSlotBasisReader (i : Fin q) (d : D) : Matrix H H ℂ :=
  m * insertRightUnit (z (oneWireBasisPoint d) i)

local notation "A" => physicalRegularSlotBasisReader (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
