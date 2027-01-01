module

public import SymPlGH.Core.OpeningTripleTensoratorCoherence
public import SymPlGH.Core.Physical.PhysicalRegularMatrixModel

/-!
# The successive word in the physical regular opening

Naturality of the physical cable COPY and the regular
support makes the restricted coproduct natural. The word
passage therefore gives the two actual ternary tensorators
with matching values in their common coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid

end SymPlGH.CopyPartition
