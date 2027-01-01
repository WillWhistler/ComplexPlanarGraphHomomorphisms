module

public import SymPlGH.Core.Physical.PhysicalRegularPointChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# A point in the coordinate chart of the opening

On each numbered coordinate the opened point acts by
multiplication by the corresponding regular slot point.
Applying this operator to the unit gives the state of the
point in all the coordinates of the opening.
-/

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "W" => (Fin (n + 3) → C)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "Ω" => physicalRegularOpeningMatrix (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
