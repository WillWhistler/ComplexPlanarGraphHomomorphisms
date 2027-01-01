module

public import SymPlGH.Core.OpeningSlotPassageMatrix
public import SymPlGH.Core.Physical.PhysicalRegularSlotMultiplication
/-!
# The physical chart makes a natural code passage trivial

The slot map is natural for its code passage into the base.
The right action undoes that passage and then reads exactly
the physical slot of the opening chart.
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
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin (n + 3) → C)
local notation "H₁" => (Fin 1 → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "β" => physicalRegularSlotMultiplication (n := n) R square braid self fix natural
local notation "B" => physicalRegularOpeningMatrix (n := n) R square braid self fix natural
local notation "I" => (1 : Matrix H H ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ W)

end SymPlGH.CopyPartition
