module

public import SymPlGH.Core.PartitionProjectionProducts
public import SymPlGH.Core.RegularTupleProjector
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj

/-!
# The inclusion-exclusion coefficients of the regular idempotent

The same linear combination of partition projections defines the
distinct-tuple projector in every realization of the pair tests.
In coordinates the resulting indicator selects the injective tuples.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical

variable {I : Type*} [Fintype I]

/-- The equivalence closure of an explicit finite set of comparisons. -/
def partitionGeneratedByPairs (s : Finset (I × I)) : Setoid I :=
  Relation.EqvGen.setoid (fun i j => (i, j) ∈ s)

/-- The comparisons with different positions. -/
def differentPositionPairs (I : Type*) [Fintype I] : Finset (I × I) :=
  Finset.univ.filter (fun ij => ij.1 ≠ ij.2)

variable {A : Type*} [CommRing A]

private theorem partitionProjection_eq_prod_pairs (E : I → I → A)
    (refl : ∀ i, E i i = 1) (symm : ∀ i j, E i j = E j i)
    (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k)
    (s : Finset (I × I)) :
    partitionProjection E (partitionGeneratedByPairs s) = ∏ ij ∈ s, E ij.1 ij.2 := by
  rw [partitionGeneratedByPairs, partitionProjection_eq_prod_generators E refl symm idem trans]
  apply Finset.prod_congr
  · ext ⟨i, j⟩
    simp
  · intro ij _
    rfl

/-- Expand the product of the complementary equality tests as a
linear expression involving the partition projections. -/
theorem distinctTupleProjection_expansion (E : I → I → A)
    (refl : ∀ i, E i i = 1) (symm : ∀ i j, E i j = E j i)
    (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k) :
    distinctTupleProjection E =
      ∑ s ∈ (differentPositionPairs I).powerset,
        (-1 : A) ^ s.card * partitionProjection E (partitionGeneratedByPairs s) := by
  unfold distinctTupleProjection differentPositionPairs
  rw [Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, partitionProjection_eq_prod_pairs E refl symm idem trans]

variable {C K : Type*} [Field K]

/-- The product of the coordinate equality tests reads the partition tensor. -/
theorem partitionProjection_coordinate (p : Setoid I) (x : I → C) :
    partitionProjection (fun i j => if x i = x j then (1 : K) else 0) p = partitionTensor p x := by
  unfold partitionProjection partitionTensor
  by_cases h : p ≤ Setoid.ker x
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro ij m
    exact ite_eq_left (h (Finset.mem_filter.mp m).2)
  · rw [ite_eq_right h]
    have bad : ∃ i j, p i j ∧ x i ≠ x j := by
      by_contra! supported
      exact h (fun i j e => supported i j e)
    obtain ⟨i, j, relation, distinct⟩ := bad
    exact Finset.prod_eq_zero (i := (i, j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, relation⟩) (ite_eq_right distinct)

/-- The inclusion-exclusion expression of the regular idempotent
evaluates to the indicator of injective tuples. -/
theorem injectiveTupleIndicator_partitionExpansion (x : I → C) :
    (∑ s ∈ (differentPositionPairs I).powerset,
        (-1 : K) ^ s.card * partitionTensor (partitionGeneratedByPairs s) x) =
      if Function.Injective x then 1 else 0 := by
  let E (i j : I) : K := if x i = x j then 1 else 0
  have refl : ∀ i, E i i = 1 := fun i => by simp [E]
  have symm : ∀ i j, E i j = E j i := by
    intro i j
    by_cases h : x i = x j <;> simp [E, h, eq_comm]
  have idem : ∀ i j, E i j * E i j = E i j := by
    intro i j
    by_cases h : x i = x j <;> simp [E, h]
  have trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k := by
    intro i j k
    by_cases l : x i = x j <;> by_cases r : x j = x k <;> simp [E, l, r]
  have exp := distinctTupleProjection_expansion E refl symm idem trans
  have reads : distinctTupleProjection E = if Function.Injective x then 1 else 0 := by
    simpa only [distinctTupleProjection, Finset.prod_apply, Pi.sub_apply, Pi.one_apply] using
      (distinctTupleProjection_read (K := K) x)
  have each (s : Finset (I × I)) :
      partitionProjection E (partitionGeneratedByPairs s) =
        partitionTensor (partitionGeneratedByPairs s) x :=
    partitionProjection_coordinate _ x
  rw [reads] at exp
  simpa only [each] using exp.symm

end SymPlGH.CopyPartition
