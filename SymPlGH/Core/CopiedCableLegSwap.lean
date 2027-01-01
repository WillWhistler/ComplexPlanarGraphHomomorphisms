module

public import SymPlGH.Core.InterleavedCopyLocality

/-!
# Swapping the legs of a copied cable

An exchange of the two members of a copied pair fixes that COPY.
Exchanging all the pairs therefore fixes independent COPY on the
whole cable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {k : ℕ}

/-- Swap the two members of each selected copied pair. -/
def selectedCopiedLegSwap (s : Finset (Fin k)) : Perm (Fin (k + k)) :=
  let f := fun j : Fin (k + k) =>
    pairedCablePort (copiedPortSlot j)
      (if copiedPortSlot j ∈ s then swap (0 : Fin 2) 1 (copiedPortLeg j) else copiedPortLeg j)
  { toFun := f
    invFun := f
    left_inv := by
      intro j
      by_cases mem : copiedPortSlot j ∈ s <;>
        simp [f, mem, Equiv.swap_apply_self]
    right_inv := by
      intro j
      by_cases mem : copiedPortSlot j ∈ s <;>
        simp [f, mem, Equiv.swap_apply_self] }

/-- The selected leg swap keeps the slot of a copied port and exchanges its two legs exactly when
    the slot lies in the selected set. -/
theorem selectedCopiedLegSwap_apply (s : Finset (Fin k)) (j : Fin (k + k)) :
    selectedCopiedLegSwap s j = pairedCablePort (copiedPortSlot j)
      (if copiedPortSlot j ∈ s then swap (0 : Fin 2) 1 (copiedPortLeg j) else copiedPortLeg j) :=
  rfl

/-- The selected leg swap is an involution. -/
theorem selectedCopiedLegSwap_inv (s : Finset (Fin k)) : (selectedCopiedLegSwap s)⁻¹ = selectedCopiedLegSwap s := by
  apply Equiv.ext
  intro j
  rfl

/-- Swapping no copied legs is the identity. -/
theorem selectedCopiedLegSwap_empty : selectedCopiedLegSwap (∅ : Finset (Fin k)) = 1 := by
  apply Equiv.ext
  intro j
  simp only [selectedCopiedLegSwap_apply, Finset.notMem_empty, ite_false, pairedCablePort_slot_leg, Perm.one_apply]

/-- Swapping the legs of one more cable composes with one more transposition. -/
theorem selectedCopiedLegSwap_insert {s : Finset (Fin k)} {i : Fin k} (fresh : i ∉ s) :
    selectedCopiedLegSwap (insert i s) =
      swap (pairedCablePort i 0) (pairedCablePort i 1) * selectedCopiedLegSwap s := by
  apply Equiv.ext
  intro j
  obtain ⟨u, l, rfl⟩ : ∃ (u : Fin k) (l : Fin 2), pairedCablePort u l = j :=
    ⟨copiedPortSlot j, copiedPortLeg j, pairedCablePort_slot_leg j⟩
  simp only [Perm.mul_apply, selectedCopiedLegSwap_apply, copiedPortSlot_pairedCablePort,
    copiedPortLeg_pairedCablePort]
  by_cases same : u = i
  · subst u
    simp only [Finset.mem_insert_self, fresh, ite_true, ite_false]
    fin_cases l <;> simp
  · let l' := if u ∈ s then swap (0 : Fin 2) 1 l else l
    have a : pairedCablePort u l' ≠ pairedCablePort i 0 := by
      intro h
      exact same (by simpa only [copiedPortSlot_pairedCablePort] using congrArg copiedPortSlot h)
    have b : pairedCablePort u l' ≠ pairedCablePort i 1 := by
      intro h
      exact same (by simpa only [copiedPortSlot_pairedCablePort] using congrArg copiedPortSlot h)
    simp only [Finset.mem_insert, same, false_or]
    exact (swap_apply_of_ne_of_ne a b).symm

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)

local notation "q" => (n + 2)
local notation "ρ" => physicalExchangeRepresentation (n := (n + 2) + (n + 1)) R square braid
local notation "D" => interleavedCableCopy (C := C) (n + 2)

include fix in
private theorem oneCopiedLegSwap_interleavedCableCopy (i : Fin q) :
    ρ (swap (pairedCablePort i 0) (pairedCablePort i 1)) * D = D := by
  let j : Fin (q + (n + 1)) := ⟨2 * i.val, by have := i.isLt; omega⟩
  have p₀ : j.castSucc = pairedCablePort i 0 := Fin.ext rfl
  have p₁ : j.succ = pairedCablePort i 1 := Fin.ext rfl
  have pair : adjacentSwap j = swap (pairedCablePort i 0) (pairedCablePort i 1) := by
    rw [adjacentSwap, p₀, p₁]
  let f : Fin 1 ↪ Fin q := ⟨fun _ => i, by intro a b _; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  let Q : Matrix (Fin (1 + 1) → C) (Fin 1 → C) ℂ := interleavedCableCopy 1
  have fixed : R * Q = Q * (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) := by
    rw [Matrix.mul_one]
    ext y x
    let R' : Matrix (Fin (1 + 1) → C) (Fin (1 + 1) → C) ℂ := R
    change (R' * interleavedCableCopy (C := C) 1) y x = interleavedCableCopy (C := C) 1 y x
    rw [mul_interleavedCableCopy_apply (n := 1) R' y x, interleavedCableCopy_apply]
    have constant : Core.interleavedCableCopyRow 1 x = fun _ => x 0 := by
      funext j
      fin_cases j <;> rfl
    rw [constant]; exact fix (x 0) y
  have ports : doubledCablePortEmbedding f = adjacentWirePorts j := by
    apply Function.Embedding.ext
    intro a
    apply Fin.ext
    change 2 * i.val + a.val % 2 = 2 * i.val + a.val
    have := a.isLt
    omega
  have read := interleavedCableCopy_localize f R (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ) fixed
  rw [ports, map_one, Matrix.mul_one] at read
  rw [← pair, physicalExchangeRepresentation_swap]
  exact read

include fix in
/-- Swapping any collection of copied pairs fixes the interleaved
physical COPY of the cable. -/
theorem selectedCopiedLegSwap_interleavedCableCopy (s : Finset (Fin q)) :
    ρ (selectedCopiedLegSwap s) * D = D := by
  induction s using Finset.induction_on with
  | empty => rw [selectedCopiedLegSwap_empty, map_one, Matrix.one_mul]
  | insert i s fresh ih =>
    rw [selectedCopiedLegSwap_insert fresh, map_mul, Matrix.mul_assoc, ih,
      oneCopiedLegSwap_interleavedCableCopy R square braid fix i]

end SymPlGH.CopyPartition
