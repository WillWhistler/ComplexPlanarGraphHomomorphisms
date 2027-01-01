module

public import SymPlGH.Core.Physical.PhysicalRegularRecordPointAction

/-!
# Coefficient blocks of an opened right action

The code block of the inverse passage is the adjoint of the
block read by the point effect. Hence a Hermitian family of
reader blocks gives the same matrices in both orientations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {D Y : Type*} [Fintype D] [Fintype Y] [DecidableEq Y]

variable {H : Type*} [Fintype H] [DecidableEq H]

local notation "I" => (1 : Matrix H H ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "B" => (Fin (n + 2) → C)
local notation "D₁" => (Fin 1 → C)
local notation "IB" => (1 : Matrix B B ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "μ" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
