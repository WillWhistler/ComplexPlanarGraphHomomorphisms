module

public import SymPlGH.Core.SupportedOpeningTensorator
public import SymPlGH.Core.PartialIsometryOnKernelComplement

/-!
# The opening tensorator on its initial space

The coisometric tensorator identifies the complement of its
kernel with the supported opened carrier. Both spaces are
subspaces of the finite ambient word coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker InnerProductSpace

variable {U Y Z : Type*}
  [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "H" => (Fin (n + 2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid

end SymPlGH.CopyPartition
