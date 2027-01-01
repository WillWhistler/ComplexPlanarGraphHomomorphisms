module

public import SymPlGH.Core.Physical.PhysicalCableCopyPermutation
public import SymPlGH.Core.RegularProductMatchingCopy

/-!
# Equality tests read through the physical coproduct

A test between two old slots can be read on the first
member of each copied pair. The local comparison uses the
two-wire COPY laws, then moves its slots by coherent exchange.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "D₂" => interleavedCableCopy (C := C) 2
local notation "E₂" => physicalCopyPairTest (n := 0) R square braid
local notation "E₄" => physicalCopyPairTest (n := 2) R square braid

include self fix natural in
private theorem localCopyPairTest_intertwine :
    E₄ (0 : Fin 4) 2 * D₂ = D₂ * E₂ (0 : Fin 2) 1 := by
  have copy : E₄ (0 : Fin 4) 1 * D₂ = D₂ :=
    interleavedCableCopy_matching_test R square braid self fix natural (0 : Fin 2)
  have replace := physicalCopyPairTest_replace_on_copiedCable (n := 0) R square braid self fix natural
    (0 : Fin 4) 1 2 D₂ copy
  rw [replace,
    physicalCopyPairTest_consecutive R square braid self fix natural
      (show (1 : Fin 4).val + 1 = (2 : Fin 4).val from rfl),
    physicalCopyPairTest_consecutive R square braid self fix natural
      (show (0 : Fin 2).val + 1 = (1 : Fin 2).val from rfl)]
  ext y x
  rw [coordinateEqualityProjection, coordinateEqualityProjection, Matrix.diagonal_mul, Matrix.mul_diagonal,
    interleavedCableCopy_apply]
  by_cases condition : y = Core.interleavedCableCopyRow 2 x
  · subst y
    change (if x 0 = x 1 then (1 : ℂ) else 0) * (if _ = _ then 1 else 0) =
      (if _ = _ then 1 else 0) * (if x 0 = x 1 then (1 : ℂ) else 0)
    simp
  · simp [condition]

variable {n : ℕ}

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := (n + 2) + (n + 1)) R square braid
local notation "D" => interleavedCableCopy (C := C) (n + 2)
local notation "F" => physicalCopyPairTest (n := n) R square braid
local notation "E" => physicalCopyPairTest (n := (n + 2) + n) R square braid

include self fix natural in
private theorem firstCopyPairTest_intertwine :
    E (pairedCablePort (firstOfPair n) 0) (pairedCablePort (secondOfPair n) 0) * D =
      D * F (firstOfPair n) (secondOfPair n) := by
  let f := adjacentWirePorts (0 : Fin (n + 1))
  let g := doubledCablePortEmbedding f
  have fConsecutive : PreservesConsecutivePorts f := by
    intro i
    have eq : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rfl
  have gValue (i : Fin 4) : (g i).val = i.val := by
    change 2 * (0 + i.val / 2) + i.val % 2 = i.val
    omega
  have gConsecutive : PreservesConsecutivePorts g := by
    intro i
    rw [gValue, gValue]
    rfl
  have h := interleavedCableCopy_localize f _ _ (localCopyPairTest_intertwine R square braid self fix natural)
  change localizeMatrix g (E₄ (0 : Fin 4) 2) * D = D * localizeMatrix f (E₂ (0 : Fin 2) 1) at h
  rw [physicalCopyPairTest_localize R square braid self fix natural g gConsecutive,
    physicalCopyPairTest_localize R square braid self fix natural f fConsecutive] at h
  exact h

include self fix natural in
/-- Equality on the original cable is read by the same test on
the first members of the interleaved copies. -/
theorem interleavedCableCopy_pairTest_intertwine (i j : Fin q) :
    E (pairedCablePort i 0) (pairedCablePort j 0) * D = D * F i j := by
  by_cases equal : i = j
  · subst j
    simp
  let a := firstOfPair n
  let b := secondOfPair n
  let source : Fin 2 → Fin q := ![a, b]
  let target : Fin 2 → Fin q := ![i, j]
  have diff : a ≠ b := by
    intro h
    have impossible : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have sourceInj : source.Injective := by
    intro x y same
    fin_cases x <;> fin_cases y <;> simp_all [source, Ne.symm diff]
  have targetInj : target.Injective := by
    intro x y same
    fin_cases x <;> fin_cases y <;> simp_all [target]
  obtain ⟨σ, moves⟩ := Perm.exists_extending_pair source target sourceInj targetInj
  let wide := doubledCablePermutation q σ
  have ha : σ a = i := moves 0
  have hb : σ b = j := moves 1
  have wa : wide (pairedCablePort a 0) = pairedCablePort i 0 := by
    simp only [wide, doubledCablePermutation_apply, copiedPortSlot_pairedCablePort, copiedPortLeg_pairedCablePort, ha]
  have wb : wide (pairedCablePort b 0) = pairedCablePort j 0 := by
    simp only [wide, doubledCablePermutation_apply, copiedPortSlot_pairedCablePort, copiedPortLeg_pairedCablePort, hb]
  have oldMove := physicalCopyPairTest_covariant R square braid self fix σ a b
  rw [ha, hb] at oldMove
  have newMove := physicalCopyPairTest_covariant R square braid self fix wide
    (pairedCablePort a 0) (pairedCablePort b 0)
  rw [wa, wb] at newMove
  have positive : ρ₁ wide * D = D * ρ₀ σ :=
    interleavedCableCopy_permutation R square braid natural σ
  have negative : ρ₁ wide⁻¹ * D = D * ρ₀ σ⁻¹ := by
    simpa only [map_inv] using interleavedCableCopy_permutation R square braid natural σ⁻¹
  rw [← newMove, ← oldMove, conjugateByPermutation, conjugateByPermutation]
  change (ρ₁ wide * E (pairedCablePort a 0) (pairedCablePort b 0) * ρ₁ wide⁻¹) * D =
    D * (ρ₀ σ * F a b * ρ₀ σ⁻¹)
  calc
    _ = (ρ₁ wide * E (pairedCablePort a 0) (pairedCablePort b 0)) * (D * ρ₀ σ⁻¹) := by
      rw [Matrix.mul_assoc _ (ρ₁ wide⁻¹), negative]
    _ = (ρ₁ wide * D) * F a b * ρ₀ σ⁻¹ := by
      rw [Matrix.mul_assoc (ρ₁ wide), ← Matrix.mul_assoc (E (pairedCablePort a 0) (pairedCablePort b 0)),
        firstCopyPairTest_intertwine R square braid self fix natural]
      simp only [Matrix.mul_assoc, a, b]
    _ = _ := by rw [positive]; simp only [Matrix.mul_assoc]

end SymPlGH.CopyPartition
