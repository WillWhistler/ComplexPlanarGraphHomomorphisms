module

public import SymPlGH.Core.LocalDoubleCopyNaturality
public import SymPlGH.Core.Physical.PhysicalExchangeLocality

/-!
# Relabelling independently copied wires

A permutation of the input slots acts on the copied cable by
moving both members of every pair. The elementary two-wire
COPY law implies this intertwining for every permutation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

def copiedCablePortEquiv (n : ℕ) : Fin (n + n) ≃ Fin n × Fin 2 where
  toFun j := (copiedPortSlot j, copiedPortLeg j)
  invFun i := pairedCablePort i.1 i.2
  left_inv := pairedCablePort_slot_leg
  right_inv _ := Prod.ext (copiedPortSlot_pairedCablePort _ _) (copiedPortLeg_pairedCablePort _ _)

/-- Move each original slot together with both interleaved copies. -/
def doubledCablePermutation (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + n)) where
  toFun σ := (copiedCablePortEquiv n).trans ((σ.prodCongr (Equiv.refl _)).trans (copiedCablePortEquiv n).symm)
  map_one' := by
    apply Equiv.ext
    intro j
    exact pairedCablePort_slot_leg j
  map_mul' σ τ := by
    apply Equiv.ext
    intro j
    change pairedCablePort (σ (τ (copiedPortSlot j))) (copiedPortLeg j) =
      pairedCablePort (σ (copiedPortSlot (pairedCablePort (τ (copiedPortSlot j)) (copiedPortLeg j))))
        (copiedPortLeg (pairedCablePort (τ (copiedPortSlot j)) (copiedPortLeg j)))
    simp only [copiedPortSlot_pairedCablePort, copiedPortLeg_pairedCablePort]

/-- The doubled permutation sends a copied port to the port with the same leg at slot `σ` of its
    slot. -/
theorem doubledCablePermutation_apply {n : ℕ} (σ : Perm (Fin n)) (j : Fin (n + n)) :
    doubledCablePermutation n σ j = pairedCablePort (σ (copiedPortSlot j)) (copiedPortLeg j) :=
  rfl

private theorem doubledCablePermutation_two_swap :
    doubledCablePermutation 2 (swap (0 : Fin 2) 1) = exchangeCopiedPairs := by
  apply Equiv.ext
  intro j
  fin_cases j <;> decide

variable {n : ℕ}

private theorem adjacentWirePorts_zero (i : Fin (n + 1)) :
    adjacentWirePorts i (0 : Fin 2) = i.castSucc := Fin.ext rfl

private theorem adjacentWirePorts_one (i : Fin (n + 1)) :
    adjacentWirePorts i (1 : Fin 2) = i.succ := Fin.ext rfl

private theorem doubledCablePortEmbedding_adjacent_value (i : Fin (n + 1)) (j : Fin 4) :
    (doubledCablePortEmbedding (adjacentWirePorts i) j).val = 2 * i.val + j.val := by
  change 2 * (i.val + j.val / 2) + j.val % 2 = 2 * i.val + j.val
  omega

/-- The lift of an adjacent transposition is the local exchange
of its two copied pairs. -/
theorem doubledCablePermutation_adjacentSwap (i : Fin (n + 1)) :
    doubledCablePermutation (n + 2) (adjacentSwap i) =
      Perm.viaEmbeddingHom (doubledCablePortEmbedding (adjacentWirePorts i)) exchangeCopiedPairs := by
  let f := adjacentWirePorts i
  let g := doubledCablePortEmbedding f
  have placed (u : Fin 2) : adjacentSwap i (f u) = f (swap (0 : Fin 2) 1 u) := by
    fin_cases u
    · change adjacentSwap i (adjacentWirePorts i 0) = adjacentWirePorts i (swap (0 : Fin 2) 1 0)
      rw [adjacentSwap, swap_apply_left, adjacentWirePorts_zero, swap_apply_left, adjacentWirePorts_one]
    · change adjacentSwap i (adjacentWirePorts i 1) = adjacentWirePorts i (swap (0 : Fin 2) 1 1)
      rw [adjacentSwap, swap_apply_right, adjacentWirePorts_one, swap_apply_right, adjacentWirePorts_zero]
  apply Equiv.ext
  intro j
  rw [Perm.viaEmbeddingHom_apply]
  by_cases inside : j ∈ Set.range g
  · obtain ⟨k, rfl⟩ := inside
    change doubledCablePermutation (n + 2) (adjacentSwap i) (g k) = exchangeCopiedPairs.viaEmbedding g (g k)
    rw [Perm.viaEmbedding_apply, doubledCablePermutation_apply,
      copiedPortSlot_doubledCablePortEmbedding, copiedPortLeg_doubledCablePortEmbedding, placed,
      ← doubledCablePermutation_two_swap, doubledCablePermutation_apply, doubledCablePortEmbedding_pairedCablePort]
  · have outside : copiedPortSlot j ∉ Set.range f :=
      (not_congr (mem_range_doubledCablePortEmbedding f j)).1 inside
    have left : copiedPortSlot j ≠ i.castSucc := fun eq =>
      outside ⟨0, (adjacentWirePorts_zero i).trans eq.symm⟩
    have right : copiedPortSlot j ≠ i.succ := fun eq =>
      outside ⟨1, (adjacentWirePorts_one i).trans eq.symm⟩
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ inside, doubledCablePermutation_apply,
      adjacentSwap, swap_apply_of_ne_of_ne left right, pairedCablePort_slot_leg]

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := (n + 2) + (n + 1)) R square braid
local notation "D" => interleavedCableCopy (C := C) (n + 2)

include natural in
private theorem interleavedCableCopy_adjacentSwap (i : Fin (n + 1)) :
    ρ₁ (doubledCablePermutation q (adjacentSwap i)) * D = D * ρ₀ (adjacentSwap i) := by
  let g := doubledCablePortEmbedding (adjacentWirePorts i)
  have ports : PreservesConsecutivePorts g := by
    intro j
    change (doubledCablePortEmbedding (adjacentWirePorts i) j.castSucc).val + 1 =
      (doubledCablePortEmbedding (adjacentWirePorts i) j.succ).val
    rw [doubledCablePortEmbedding_adjacent_value, doubledCablePortEmbedding_adjacent_value]
    rfl
  have placed :
      ρ₁ (doubledCablePermutation q (adjacentSwap i)) =
        localizeMatrix g (physicalExchangeRepresentation R square braid exchangeCopiedPairs) := by
    rw [doubledCablePermutation_adjacentSwap]
    exact physicalExchangeRepresentation_viaEmbedding R square braid g ports _
  rw [placed, physicalExchangeRepresentation_swap]
  exact interleavedCableCopy_localize (adjacentWirePorts i) _ R
    (exchangeCopiedPairs_interleavedCableCopy R square braid natural)

include natural in
/-- Independent physical COPY intertwines the input permutation
with the same permutation on the pairs of output ports. -/
theorem interleavedCableCopy_permutation (σ : Perm (Fin (n + 2))) :
    ρ₁ (doubledCablePermutation q σ) * D = D * ρ₀ σ := by
  let a : Perm (Fin q) →* Matrix W W ℂ := MonoidHom.comp ρ₁ (doubledCablePermutation q)
  let b : Perm (Fin q) →* Matrix H H ℂ := ρ₀
  let permutations : Submonoid (Perm (Fin q)) :=
    { carrier := {τ | a τ * D = D * b τ}
      one_mem' := by
        change a 1 * D = D * b 1
        rw [map_one a, map_one b, Matrix.one_mul, Matrix.mul_one]
      mul_mem' := by
        intro u v hu hv
        change a u * D = D * b u at hu
        change a v * D = D * b v at hv
        change a (u * v) * D = D * b (u * v)
        rw [map_mul a, map_mul b, Matrix.mul_assoc, hv,
          ← Matrix.mul_assoc (a u) D, hu, Matrix.mul_assoc] }
  have generators : Set.range (adjacentSwap (n := n + 1)) ⊆ permutations := by
    rintro _ ⟨i, rfl⟩
    change a (adjacentSwap i) * D = D * b (adjacentSwap i)
    exact interleavedCableCopy_adjacentSwap R square braid natural i
  have closure := Submonoid.closure_le.mpr generators
  rw [adjacentSwap_closure] at closure
  change σ ∈ permutations
  exact closure (Submonoid.mem_top σ)

end SymPlGH.CopyPartition
