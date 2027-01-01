module

public import SymPlGH.Core.Physical.PhysicalCopyPartitionComparison
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Trace of the physical distinct-tuple projection

Coherent exchange conjugates a partition projection to its
diagonal coordinate form. Trace therefore reads the same
inclusion-exclusion count in the physical and coordinate
realizations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical ComplexOrder

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "P" => physicalPartitionProjection R square braid self fix natural
local notation "B" => (Fin (n + 2) → C)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- The trace of a physical partition projection counts the colour
assignments satisfying its equalities. -/
theorem physicalPartitionProjection_trace_sum (p : Setoid (Fin (n + 2))) :
    (P p).trace = ∑ x : B, (partitionTensor p x : ℂ) := by
  obtain ⟨σ, h⟩ := exists_grouped_partition p
  let ρ : Equiv.Perm (Fin (n + 2)) →* Matrix B B ℂ := physicalExchangeRepresentation R square braid
  have value : P p = conjugateByPermutation ρ σ (P (p.comap σ)) :=
    (physicalPartitionProjection_conjugate R square braid self fix natural σ p).symm
  calc
    (P p).trace = (P (p.comap σ)).trace := by
      rw [value, conjugateByPermutation, Matrix.trace_mul_comm, ← mul_assoc,
        ← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = ∑ x : B, partitionTensor (p.comap σ) x := by
      rw [h, physicalPartitionProjection_eq_diagonal_of_adjacentGenerators R square braid self fix natural
        _ (fun _ _ ht => ht.1), Matrix.trace_diagonal]
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl C))
      intro x
      rw [Setoid.comap_equiv_eq_map_symm, partitionTensor_map]
      rfl

omit [Fintype C] in
private theorem diagonal_partitionTensor_adjoint (p : Setoid (Fin (n + 2))) :
    (diagonal (partitionTensor (C := C) (K := ℂ) p))ᴴ =
      diagonal (partitionTensor p) := by
  ext x y
  by_cases e : x = y
  · subst y
    by_cases h : p ≤ Setoid.ker x <;> simp [partitionTensor, h]
  · simp [e, Ne.symm e]

/-- The physical partition projections are self-adjoint. -/
theorem physicalPartitionProjection_adjoint (p : Setoid (Fin (n + 2))) :
    (P p)ᴴ = P p := by
  obtain ⟨σ, h⟩ := exists_grouped_partition p
  let ρ : Equiv.Perm (Fin (n + 2)) →* Matrix B B ℂ := physicalExchangeRepresentation R square braid
  have value : P p = conjugateByPermutation ρ σ (P (p.comap σ)) :=
    (physicalPartitionProjection_conjugate R square braid self fix natural σ p).symm
  have diagonalRead : P (p.comap σ) =
      diagonal (partitionTensor (C := C) (K := ℂ) (p.comap σ)) := by
    rw [h]
    exact physicalPartitionProjection_eq_diagonal_of_adjacentGenerators R square braid self fix natural
      _ (fun _ _ ht => ht.1)
  rw [value, conjugateByPermutation, diagonalRead]
  have adj (π : Equiv.Perm (Fin (n + 2))) : (ρ π)ᴴ = ρ π⁻¹ :=
    physicalExchangeRepresentation_conjTranspose R square braid self π
  simp only [Matrix.conjTranspose_mul, adj, inv_inv, diagonal_partitionTensor_adjoint, mul_assoc]

/-- The trace of the regular idempotent counts the injective colour
assignments on its ports. -/
theorem physicalDistinctTupleProjection_trace :
    (O).trace = ∑ x : B, if Function.Injective x then (1 : ℂ) else 0 := by
  rw [physicalDistinctTupleProjection_expansion R square braid self fix natural, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul,
    physicalPartitionProjection_trace_sum R square braid self fix natural, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have read := injectiveTupleIndicator_partitionExpansion (K := ℂ) x
  by_cases inj : Function.Injective x <;> simpa [inj] using read

/-- The physical distinct-tuple projection is self-adjoint. -/
theorem physicalDistinctTupleProjection_adjoint : Oᴴ = O := by
  rw [physicalDistinctTupleProjection_expansion R square braid self fix natural, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Matrix.conjTranspose_smul, star_pow, star_neg, star_one,
    physicalPartitionProjection_adjoint R square braid self fix natural]

/-- No summand of injective tuples exists at a width larger than
the number of colours. -/
theorem physicalDistinctTupleProjection_eq_zero_of_card_lt (size : Fintype.card C < n + 2) :
    O = 0 := by
  have squareO : O * O = O :=
    congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  refine (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := O)).1 ?_
  rw [physicalDistinctTupleProjection_adjoint R square braid self fix natural, squareO,
    physicalDistinctTupleProjection_trace R square braid self fix natural]
  apply Finset.sum_eq_zero
  intro x _
  have notInj : ¬ Function.Injective x := by
    intro inj
    have le := Fintype.card_le_of_injective x inj
    rw [Fintype.card_fin] at le
    omega
  exact ite_eq_right notInj

end SymPlGH.CopyPartition
