module

public import SymPlGH.Core.Physical.PhysicalRegularBalancedTensorator

/-!
# Matrix readout for the physical balanced tensorator

The unitary on the balanced source acts by the original
tensorator matrix. On the supported target its inverse
acts by the conjugate transpose of that matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical InnerProductSpace

variable {C Y Z : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "H" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid

end SymPlGH.CopyPartition
