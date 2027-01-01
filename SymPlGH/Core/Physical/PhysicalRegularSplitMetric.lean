module

public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Core.Physical.PhysicalRegularMatrixMetric

/-!
# Compatible split coordinates on the physical regular algebra

The physical regular summand has a split matrix chart
with the actual adjoint and the actual inner product.
The block sizes are its trace weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "X" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

end SymPlGH.CopyPartition
