module

public import SymPlGH.Core.LocalRegularCopyExchange
public import SymPlGH.Core.Physical.PhysicalRegularCopyCovariance

/-!
# Exchanging the new wires at the final two slots

With the copied slots consecutive at the end of the regular
tuple, the exchange is the corresponding local COPY-naturality
identity after the untouched prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "O₊" => regularExtendedBaseProjection (n := n) R square braid self fix natural
local notation "D" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)
local notation "D₁" => copyLastWireMatrix (C := C) (K := ℂ) (n := 1)
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural
local notation "f" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := n + 2) R square braid
local notation "prev" => Fin.castSucc (Fin.last n)
local notation "last₀" => Fin.last (n + 1)
local notation "T" => placedExchange R (Fin.last (n + 2))

private theorem physicalRegularCopy_final_slot : U last₀ = prefixWireMatrix n D₁ * O := by
  have h := physicalRegularSlotCopy_of_mover R square braid self fix natural (1 : Perm (Fin (n + 2)))
  simpa only [Perm.one_apply, map_one, inv_one, Matrix.one_mul, Matrix.mul_one, physicalRegularLastSlotCopy,
    prefixWireMatrix_copyLastWireMatrix] using h

private theorem physicalRegularCopy_penultimate_slot :
    U prev = prefixWireMatrix n (localRegularLeftCopy R) * O := by
  let s := swap prev last₀
  have adjacent : s = adjacentSwap (Fin.last n) := rfl
  have source : ρ₀ s = prefixWireMatrix n R := by
    rw [adjacent, physicalExchangeRepresentation_swap, prefixWireMatrix_eq_localize, placedExchange]
    congr 1
  have bigger : ρ₁ (Perm.viaEmbeddingHom f s) = prefixWireMatrix n (placedExchange R (0 : Fin 2)) := by
    have atFront : appendWireMatrix R = placedExchange R (0 : Fin 2) := by
      rw [appendWireMatrix_eq_localize, placedExchange]
      have ports : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) = adjacentWirePorts (0 : Fin 2) := by
        apply Function.Embedding.ext
        intro j
        exact Fin.ext (Nat.zero_add j.val).symm
      rw [ports]
    rw [← atFront, prefixWireMatrix_appendWireMatrix, ← source, appendWireMatrix_eq_localize]
    exact physicalExchangeRepresentation_viaEmbedding R square braid f (by intro i; rfl) s
  have moves : s last₀ = prev := swap_apply_right _ _
  have slot := physicalRegularSlotCopy_of_mover R square braid self fix natural s
  rw [moves, Equiv.swap_inv] at slot
  rw [slot]
  change ρ₁ (Perm.viaEmbeddingHom f s) * (D * O) * ρ₀ s =
    prefixWireMatrix n (localRegularLeftCopy R) * O
  calc
    _ = ρ₁ (Perm.viaEmbeddingHom f s) * D * ρ₀ s * O := by
      simp only [Matrix.mul_assoc, physicalDistinctTupleProjection_commute R square braid self fix natural s]
    _ = _ := by
      rw [bigger, source, ← prefixWireMatrix_copyLastWireMatrix n 1, localRegularLeftCopy,
        prefixWireMatrix_mul, prefixWireMatrix_mul]

private theorem twoSlotCopy_of_raw (i j : Fin (n + 2))
    (A B : Matrix (Fin (n + 3) → C) (Fin (n + 2) → C) ℂ)
    (hi : U i = A * O) (hj : U j = B * O) :
    V i j = (appendWireMatrix A * B) * O := by
  change appendWireMatrix (U i) * U j = _
  have extO : appendWireMatrix O = O₊ := appendWireMatrix_eq_localize _
  rw [hi, appendWireMatrix_mul, extO, Matrix.mul_assoc, regularExtendedBaseProjection_mul_slotCopy R square braid self fix natural,
    hj, ← Matrix.mul_assoc]

/-- Exchanging the two new wires interchanges a COPY from the
penultimate and last slots. -/
theorem physical_regular_final_slot_exchange :
    T * V prev last₀ = V last₀ prev := by
  have left := physicalRegularCopy_penultimate_slot (n := n) R square braid self fix natural
  have right := physicalRegularCopy_final_slot (n := n) R square braid self fix natural
  have near (j : Fin 3) : prefixWireMatrix n (placedExchange R j) = placedExchange R (Fin.natAdd n j) :=
    prefixWireMatrix_placedExchange n R j
  have localLaw := congrArg (prefixWireMatrix n) (localRegularCopy_exchange R square natural)
  rw [prefixWireMatrix_mul, prefixWireMatrix_mul, prefixWireMatrix_mul,
    prefixWireMatrix_appendWireMatrix, prefixWireMatrix_appendWireMatrix, near] at localLaw
  change T * (appendWireMatrix (prefixWireMatrix n (localRegularLeftCopy R)) * prefixWireMatrix n D₁) =
    appendWireMatrix (prefixWireMatrix n D₁) * prefixWireMatrix n (localRegularLeftCopy R) at localLaw
  rw [twoSlotCopy_of_raw R square braid self fix natural _ _ _ _ left right,
    twoSlotCopy_of_raw R square braid self fix natural _ _ _ _ right left,
    ← Matrix.mul_assoc, localLaw]

end SymPlGH.CopyPartition
