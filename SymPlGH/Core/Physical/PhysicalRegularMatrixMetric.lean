module

public import SymPlGH.Core.FrobeniusRegularMetric
public import SymPlGH.Core.Physical.PhysicalRegularUnitTrace

/-!
# The physical metric in the regular coordinates

The COPY unit has the squared norm required by the
regular trace argument. Evaluating the regular matrix
model at this unit gives the actual opened inner product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "X" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

end SymPlGH.CopyPartition
