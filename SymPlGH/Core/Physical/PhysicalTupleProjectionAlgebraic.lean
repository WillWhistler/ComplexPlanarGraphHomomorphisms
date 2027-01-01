module

public import SymPlGH.Core.Physical.PhysicalCopyPartitionComparison
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Algebraic entries of the physical distinct-tuple projection

A local exchange with algebraic entries places on a cable with algebraic entries; the coherent
exchanges are products of placed adjacent exchanges, the physical pair tests are conjugates of a
diagonal test by exchanges, and the distinct-tuple projection is a product of differences of
tests. So every one of them has algebraic entries.

* `physicalExchangeRepresentation_algebraic`, `physicalCopyPairTest_algebraic`,
  `physicalDistinctTupleProjection_algebraic`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C]

private theorem alg_mul {X : Type*} [Fintype X] {M N : Matrix X X ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) :
    ∀ i j, IsAlgebraic ℚ ((M * N) i j) := fun i j => by
  rw [Matrix.mul_apply]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun s _ =>
    mem_algebraicClosure_iff.mpr ((hM i s).mul (hN s j)))

private theorem alg_one {X : Type*} [DecidableEq X] :
    ∀ i j, IsAlgebraic ℚ ((1 : Matrix X X ℂ) i j) := fun i j => by
  rw [Matrix.one_apply]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- **Placed exchanges are algebraic**: the coherent exchange of a local exchange with algebraic
entries has algebraic entries. -/
theorem physicalExchangeRepresentation_algebraic {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (alg : ∀ x y, IsAlgebraic ℚ (R x y))
    (σ : Equiv.Perm (Fin (n + 1))) (u v : Fin (n + 1) → C) :
    IsAlgebraic ℚ (physicalExchangeRepresentation R square braid σ u v) := by
  let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
    { carrier := {τ | ∀ u v, IsAlgebraic ℚ (physicalExchangeRepresentation R square braid τ u v)}
      mul_mem' := fun {a b} ha hb => by
        change ∀ u v, IsAlgebraic ℚ (physicalExchangeRepresentation R square braid (a * b) u v)
        rw [map_mul]
        exact alg_mul ha hb
      one_mem' := by
        change ∀ u v, IsAlgebraic ℚ (physicalExchangeRepresentation R square braid 1 u v)
        rw [map_one]
        exact alg_one }
  have top : S = ⊤ := by
    rw [eq_top_iff, ← adjacentSwap_closure n, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    change ∀ u v, IsAlgebraic ℚ (physicalExchangeRepresentation R square braid (adjacentSwap i) u v)
    intro u v
    rw [physicalExchangeRepresentation_swap, placedExchange, localizeMatrix_apply]
    split
    · exact alg _ _
    · exact isAlgebraic_zero
  have mem : σ ∈ S := by rw [top]; trivial
  exact mem u v

/-- **Physical pair tests are algebraic** for a local exchange with algebraic entries. -/
theorem physicalCopyPairTest_algebraic {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (alg : ∀ x y, IsAlgebraic ℚ (R x y))
    (i j : Fin (n + 2)) (u v : Fin (n + 2) → C) :
    IsAlgebraic ℚ (physicalCopyPairTest R square braid i j u v) := by
  unfold physicalCopyPairTest transportedPairTest
  split
  · exact alg_one u v
  · unfold conjugateByPermutation
    refine alg_mul (alg_mul (physicalExchangeRepresentation_algebraic R square braid alg _)
      (fun a b => ?_)) (physicalExchangeRepresentation_algebraic R square braid alg _) u v
    rw [coordinateEqualityProjection, Matrix.diagonal_apply]
    split
    · split
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
    · exact isAlgebraic_zero

/-- **The distinct-tuple projection is algebraic** for a local exchange with algebraic entries. -/
theorem physicalDistinctTupleProjection_algebraic {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
    (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (natural : SatisfiesCopyNaturality R) (alg : ∀ x y, IsAlgebraic ℚ (R x y))
    (u v : Fin (n + 2) → C) :
    IsAlgebraic ℚ
      ((physicalDistinctTupleProjection (n := n) R square braid self fix natural).val u v) := by
  let _ := physicalEqualityAlgebraCommRing (n := n) R square braid self fix natural
  let p : physicalEqualityAlgebra (n := n) R square braid → Prop :=
    fun x => ∀ u v, IsAlgebraic ℚ (x.val u v)
  suffices h : p (distinctTupleProjection (equalityElement R square braid)) from h u v
  unfold distinctTupleProjection
  refine Finset.prod_induction _ p (fun a b ha hb => alg_mul ha hb) alg_one ?_
  intro ij _ u v
  change IsAlgebraic ℚ ((1 - physicalCopyPairTest R square braid ij.1 ij.2) u v)
  rw [Matrix.sub_apply]
  exact (alg_one u v).sub (physicalCopyPairTest_algebraic R square braid alg ij.1 ij.2 u v)

end SymPlGH.CopyPartition
