module

public import SymPlGH.Core.Physical.PhysicalDistinctTupleTrace

/-!
# Weighted trace of the physical distinct-tuple projection

A diagonal weight `δ` on colour tuples that the coherent exchanges move with the ports
(`ρ(π) diag δ = diag (δ ∘ (· ∘ π)) ρ(π)`) can be inserted into the trace count of the
distinct-tuple projection: `tr(diag δ · O)` is the weighted count of injective tuples. Each
partition projection is an exchange conjugate of its diagonal form; the weight moves through the
exchange and the tuples are relabelled.

* `physicalDistinctTupleProjection_weighted_trace`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "P" => physicalPartitionProjection R square braid self fix natural
local notation "B" => (Fin (n + 2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- The weighted trace of a physical partition projection counts the weighted colour assignments
satisfying its equalities. -/
theorem physicalPartitionProjection_weighted_trace (δ : B → ℂ)
    (cov : ∀ π : Equiv.Perm (Fin (n + 2)), physicalExchangeRepresentation R square braid π * diagonal δ =
      diagonal (fun v => δ (v ∘ π)) * physicalExchangeRepresentation R square braid π)
    (p : Setoid (Fin (n + 2))) :
    (diagonal δ * P p).trace = ∑ x : B, δ x * (partitionTensor p x : ℂ) := by
  obtain ⟨σ, h⟩ := exists_grouped_partition p
  let ρ : Equiv.Perm (Fin (n + 2)) →* Matrix B B ℂ := physicalExchangeRepresentation R square braid
  have value : P p = conjugateByPermutation ρ σ (P (p.comap σ)) :=
    (physicalPartitionProjection_conjugate R square braid self fix natural σ p).symm
  have diagonalRead : P (p.comap σ) = diagonal (partitionTensor (C := C) (K := ℂ) (p.comap σ)) := by
    rw [h]
    exact physicalPartitionProjection_eq_diagonal_of_adjacentGenerators R square braid self fix natural
      _ (fun _ _ ht => ht.1)
  have move : ρ σ⁻¹ * diagonal δ * ρ σ = diagonal (fun v => δ (v ∘ ⇑σ⁻¹)) := by
    rw [cov σ⁻¹, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
  calc
    (diagonal δ * P p).trace = (ρ σ⁻¹ * diagonal δ * ρ σ * P (p.comap σ)).trace := by
      rw [value, conjugateByPermutation, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = ∑ x : B, δ (x ∘ ⇑σ⁻¹) * partitionTensor (p.comap σ) x := by
      rw [move, diagonalRead, diagonal_mul_diagonal, Matrix.trace_diagonal]
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl C))
      intro x
      rw [Setoid.comap_equiv_eq_map_symm, partitionTensor_map]
      rfl

/-- **The weighted trace of the regular idempotent** counts the weighted injective colour
assignments on its ports. -/
theorem physicalDistinctTupleProjection_weighted_trace (δ : B → ℂ)
    (cov : ∀ π : Equiv.Perm (Fin (n + 2)), physicalExchangeRepresentation R square braid π * diagonal δ =
      diagonal (fun v => δ (v ∘ π)) * physicalExchangeRepresentation R square braid π) :
    (diagonal δ * O).trace = ∑ x : B, if Function.Injective x then δ x else 0 := by
  rw [physicalDistinctTupleProjection_expansion R square braid self fix natural, Matrix.mul_sum,
    Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    physicalPartitionProjection_weighted_trace R square braid self fix natural δ cov,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have read := injectiveTupleIndicator_partitionExpansion (K := ℂ) x
  calc ∑ s ∈ (differentPositionPairs (Fin (n + 2))).powerset,
        (-1 : ℂ) ^ s.card * (δ x * partitionTensor (partitionGeneratedByPairs s) x)
      = δ x * ∑ s ∈ (differentPositionPairs (Fin (n + 2))).powerset,
          (-1 : ℂ) ^ s.card * partitionTensor (partitionGeneratedByPairs s) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [read]; split <;> simp
