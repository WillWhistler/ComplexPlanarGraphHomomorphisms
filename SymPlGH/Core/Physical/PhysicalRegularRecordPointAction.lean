module

public import SymPlGH.Core.Physical.PhysicalRegularCodeReader
public import SymPlGH.Core.OpeningRightActionAtPoint
public import SymPlGH.Core.Physical.PhysicalRegularOpeningPassageRead

/-!
# The point right action of the physical opening

The regular chart's readout of the point is the inserted right
factor. In the original code coordinates this action uses the
adjoint blocks of the point reader, with base multiplication by
the corresponding columns of the slot map.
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
local notation "H₁" => (Fin 1 → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
