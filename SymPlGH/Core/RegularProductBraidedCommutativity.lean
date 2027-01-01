module

public import SymPlGH.Core.CopiedCableLegSwap
public import SymPlGH.Core.Physical.PhysicalRegularProductSupport

/-!
# The physical regular product is braided commutative

Moving the two grouped cable blocks through one another amounts to
swapping each pair before grouping. Those swaps fix the physical
coproduct, so its adjoint absorbs the physical block exchange.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

/-- The permutation obtained by exchanging the two grouped blocks. -/
def groupedCableBlockSwap (q : ℕ) : Perm (Fin (q + q)) :=
  (Core.cableCopyOutputShuffle q)⁻¹ * selectedCopiedLegSwap Finset.univ * Core.cableCopyOutputShuffle q

/-- The block swap is its own inverse. -/
theorem groupedCableBlockSwap_inv (q : ℕ) : (groupedCableBlockSwap q)⁻¹ = groupedCableBlockSwap q := by
  simp only [groupedCableBlockSwap, _root_.mul_inv_rev, inv_inv, selectedCopiedLegSwap_inv, mul_assoc]

private theorem cableCopyOutputShuffle_left {q : ℕ} (i : Fin q) :
    Core.cableCopyOutputShuffle q (i.castAdd q) = pairedCablePort i 0 := by
  apply Fin.ext
  simp [Core.cableCopyOutputShuffle, Core.groupedToInterleavedIndex, i.isLt, pairedCablePort]

private theorem cableCopyOutputShuffle_right {q : ℕ} (i : Fin q) :
    Core.cableCopyOutputShuffle q (Fin.natAdd q i) = pairedCablePort i 1 := by
  apply Fin.ext
  simp [Core.cableCopyOutputShuffle, Core.groupedToInterleavedIndex, pairedCablePort]

/-- The block swap sends a left index to the right block. -/
theorem groupedCableBlockSwap_left {q : ℕ} (i : Fin q) :
    groupedCableBlockSwap q (i.castAdd q) = Fin.natAdd q i := by
  rw [groupedCableBlockSwap, Perm.mul_apply, Perm.mul_apply, cableCopyOutputShuffle_left,
    selectedCopiedLegSwap_apply, copiedPortSlot_pairedCablePort, copiedPortLeg_pairedCablePort,
    ite_eq_left (Finset.mem_univ _), swap_apply_left, ← cableCopyOutputShuffle_right]
  exact (Core.cableCopyOutputShuffle q).symm_apply_apply _

/-- The block swap sends a right index to the left block. -/
theorem groupedCableBlockSwap_right {q : ℕ} (i : Fin q) :
    groupedCableBlockSwap q (Fin.natAdd q i) = i.castAdd q := by
  rw [← groupedCableBlockSwap_left i]
  have square : groupedCableBlockSwap q * groupedCableBlockSwap q = 1 := by
    rw [← groupedCableBlockSwap_inv q]
    exact inv_mul_cancel _
  exact congrFun (congrArg Equiv.toFun square) _

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ρ" => physicalExchangeRepresentation (n := (n + 2) + (n + 1)) R square braid
local notation "G" => groupedPhysicalCableCopy (n := n) R square braid
local notation "D" => physicalCableCopy (n := n) R square braid

/-- Exchange the two cables using the physical symmetry. -/
def physicalCableBlockExchange : Matrix (H × H) (H × H) ℂ :=
  (ρ (groupedCableBlockSwap q)).submatrix (Fin.appendEquiv q q) (Fin.appendEquiv q q)

local notation "T" => physicalCableBlockExchange (n := n) R square braid

variable (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)

include fix in
/-- The physical exchange of the two grouped blocks fixes the
cable coproduct. -/
theorem physicalCableBlockExchange_copy : T * D = D := by
  let e : H × H ≃ W := Fin.appendEquiv q q
  let σ := Core.cableCopyOutputShuffle q
  let s := selectedCopiedLegSwap (Finset.univ : Finset (Fin q))
  let A : Matrix W W ℂ := ρ σ⁻¹
  let B : Matrix W W ℂ := ρ s
  let F : Matrix W W ℂ := ρ σ
  let copy : Matrix W H ℂ := interleavedCableCopy q
  have fix' : B * copy = copy :=
    selectedCopiedLegSwap_interleavedCableCopy R square braid fix Finset.univ
  have cancel : F * A = 1 := by rw [show F = ρ σ from rfl, show A = ρ σ⁻¹ from rfl, ← map_mul, mul_inv_cancel, map_one]
  have exchange : ρ (groupedCableBlockSwap q) = A * B * F := by
    unfold groupedCableBlockSwap
    rw [map_mul, map_mul]
  have absorb : (A * B * F) * (A * copy) = A * copy := by
    calc
      _ = A * (B * ((F * A) * copy)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [cancel, Matrix.one_mul, fix']
  change (ρ (groupedCableBlockSwap q)).submatrix e e * Matrix.submatrix G e id = _
  rw [Matrix.submatrix_mul_equiv _ _ e e id, exchange]
  exact congrArg (fun M => Matrix.submatrix M e id) absorb

variable (self : Rᴴ = R) (natural : SatisfiesCopyNaturality R)

include self in
/-- The cable block exchange is self-adjoint. -/
theorem physicalCableBlockExchange_adjoint : Tᴴ = T := by
  let A : Matrix W W ℂ := ρ (groupedCableBlockSwap q)
  let e : H × H ≃ W := Fin.appendEquiv q q
  change (A.submatrix e e)ᴴ = A.submatrix e e
  have adj : Aᴴ = A := by
    change (ρ (groupedCableBlockSwap q))ᴴ = ρ (groupedCableBlockSwap q)
    rw [physicalExchangeRepresentation_conjTranspose R square braid self, groupedCableBlockSwap_inv]
  rw [Matrix.conjTranspose_submatrix, adj]

local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- Multiplication absorbs the physical block exchange within
the tensor square of the regular summand. -/
theorem physicalRegularProduct_braidedCommutative :
    m * ((P ⊗ₖ P) * T * (P ⊗ₖ P)) = m := by
  have fixCopy := physicalCableBlockExchange_copy (n := n) R square braid fix
  have fixProduct : Dᴴ * T = Dᴴ := by
    simpa only [Matrix.conjTranspose_mul, physicalCableBlockExchange_adjoint R square braid self]
      using congrArg Matrix.conjTranspose fixCopy
  have same : m * T = m := by
    change (P * Dᴴ) * T = P * Dᴴ
    rw [Matrix.mul_assoc, fixProduct]
  have support := physicalRegularProduct_supported (n := n) R square braid self fix natural
  rw [← Matrix.mul_assoc m, ← Matrix.mul_assoc m, support, same, support]

end SymPlGH.CopyPartition
