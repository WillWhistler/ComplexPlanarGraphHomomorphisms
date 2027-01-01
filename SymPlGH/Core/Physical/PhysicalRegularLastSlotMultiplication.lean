module

public import SymPlGH.Core.Physical.PhysicalCableLastSlotProduct
public import SymPlGH.Core.Physical.PhysicalRegularProductSupport

/-!
# Multiplying by a slot in the regular summand

The final slot map inserts units and applies the regular projection.
Absorbing this projection into the cable product identifies that
action with the adjoint of the supported final-slot COPY.
-/

@[expose] public section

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
local notation "I" => (1 : Matrix H H ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "L" => physicalRegularLastSlotCopy (n := n) R square braid self fix natural
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "last" => Fin.last (n + 1)
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ (Fin (n + 3) → C))

/-- Multiply the regular element by the slot map of an extra wire. -/
def physicalRegularSlotMultiplication (i : Fin q) : Matrix H (Fin (n + 3) → C) ℂ :=
  (m * (I ⊗ₖ γ i)).submatrix id (Equiv.symm v)

local notation "β" => physicalRegularSlotMultiplication (n := n) R square braid self fix natural

include flip in
/-- Multiplication by the final slot is exactly the adjoint of
the supported COPY at that slot. -/
theorem physicalRegularSlotMultiplication_last :
    β last = Lᴴ := by
  let J := horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1)) (1 : Matrix H₁ H₁ ℂ)
  let T := copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)
  have insertion : γ last = P * J := by
    rw [physicalRegularSlotMap, swap_self]
    change P * (physicalExchangeRepresentation R square braid (1 : Perm (Fin q)) * J) = _
    rw [map_one, Matrix.one_mul]
  have absorb := (physicalRegularProduct_absorption (n := n) R square braid self fix natural
    (physicalCableCopy_regularSupport R square braid self fix natural)).2
  have sq : P * P = P := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have adj : Pᴴ = P := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have split : I ⊗ₖ γ last = (I ⊗ₖ P) * (I ⊗ₖ J) := by
    rw [insertion, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have acted : m * (I ⊗ₖ γ last) = (P * Tᴴ).submatrix id v := calc
    _ = P * ((Dᴴ * (I ⊗ₖ P)) * (I ⊗ₖ J)) := by
      rw [split, physicalRegularProduct]
      calc
        _ = P * (Dᴴ * ((I ⊗ₖ P) * (I ⊗ₖ J))) := Matrix.mul_assoc _ _ _
        _ = _ := congrArg (fun M : Matrix H (H × H₁) ℂ => P * M) (Matrix.mul_assoc _ _ _).symm
    _ = P * (Dᴴ * (I ⊗ₖ J)) := by
      rw [absorb, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P P, sq, Matrix.mul_assoc P]
    _ = _ := by
      rw [physicalCableCopy_lastSlotMerge R square braid self flip]
      have same := Matrix.submatrix_mul_equiv P Tᴴ id (Equiv.refl H) v
      simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using same
  change (m * (I ⊗ₖ γ last)).submatrix id (Equiv.symm v) = (T * P)ᴴ
  rw [acted, Matrix.submatrix_submatrix, Matrix.conjTranspose_mul, adj]
  ext x y
  change (P * Tᴴ) x (v (Equiv.symm v y)) = (P * Tᴴ) x y
  rw [Equiv.apply_symm_apply]

end SymPlGH.CopyPartition
