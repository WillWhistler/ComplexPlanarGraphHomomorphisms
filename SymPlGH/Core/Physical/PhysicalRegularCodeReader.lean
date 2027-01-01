module

public import SymPlGH.Core.Physical.PhysicalRegularPointChart

/-!
# The code reader in the regular opening

The unscaled reader first passes the code wire through the
carrier and then reads it at the chosen point. Its restriction
to the regular unit in a slot is a sum over the original code
basis, with coefficients given by the physical slot map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {D Y : Type*} [Fintype D]

variable {C : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "W" => (Fin (n + 3) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ W)
local notation "IY" => (1 : Matrix Y Y ℂ)

end SymPlGH.CopyPartition
