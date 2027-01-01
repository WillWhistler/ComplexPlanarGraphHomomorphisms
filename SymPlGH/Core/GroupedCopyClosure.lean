module

public import SymPlGH.Core.AdjacentPartitionGrouping
public import SymPlGH.Core.PartitionProjectionProducts
public import SymPlGH.Core.PartitionTensorContraction
public import SymPlGH.Core.PartitionInvariantTensors
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
/-!
# Closed values from grouped COPY tests

A unit-preserving isometric relabelling with covariant pair tests
reduces a closed partition to consecutive tests within each class.
The resulting scalar counts one colour per class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical InnerProductSpace

section Transport

variable {I A V : Type*} [Fintype I] [CommMonoid A]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- If a relabelling intertwines the pair tests, it intertwines the
products of those tests for a whole partition. -/
theorem partitionProjection_relabel (represent : A →* Module.End ℂ V)
    (E : I → I → A) (σ : Equiv.Perm I) (U : V ≃ₗᵢ[ℂ] V)
    (covariant : ∀ i j v, U (represent (E i j) v) = represent (E (σ i) (σ j)) (U v))
    (p : Setoid I) (v : V) :
    U (represent (partitionProjection E (p.comap σ)) v) =
      represent (partitionProjection E p) (U v) := by
  let s := Finset.univ.filter (fun ij : I × I => p (σ ij.1) (σ ij.2))
  have product :
      ∏ ij ∈ s, E (σ ij.1) (σ ij.2) = partitionProjection E p := by
    unfold partitionProjection
    exact Finset.prod_equiv (σ.prodCongr σ) (fun ij => by simp [s]) (fun _ _ => rfl)
  have intertwine (t : Finset (I × I)) (x : V) :
      U (represent (∏ ij ∈ t, E ij.1 ij.2) x) =
        represent (∏ ij ∈ t, E (σ ij.1) (σ ij.2)) (U x) := by
    induction t using Finset.induction_on generalizing x with
    | empty => simp
    | insert ij t hnotMem ih =>
      rw [Finset.prod_insert hnotMem, Finset.prod_insert hnotMem, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply, covariant, ih]
  exact (intertwine s v).trans (by rw [product])

end Transport

variable {C A : Type*} [Fintype C] [CommMonoid A]

omit [Fintype C] in
private theorem product_apply_of_coordinate {n : ℕ}
    (represent : A →* Module.End ℂ (EuclideanSpace ℂ (Fin n → C)))
    (E : Fin n → Fin n → A) (s : Finset (Fin n × Fin n))
    (read : ∀ ij ∈ s, ∀ v : EuclideanSpace ℂ (Fin n → C), ∀ x,
      (represent (E ij.1 ij.2) v) x = if x ij.1 = x ij.2 then v x else 0)
    (v : EuclideanSpace ℂ (Fin n → C)) (x : Fin n → C) :
    (represent (∏ ij ∈ s, E ij.1 ij.2) v) x =
      if ∀ ij ∈ s, x ij.1 = x ij.2 then v x else 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert ij s hnotMem ih =>
    rw [Finset.prod_insert hnotMem, map_mul, Module.End.mul_apply,
      read ij (Finset.mem_insert_self _ _)]
    rw [ih (fun ab hab => read ab (Finset.mem_insert_of_mem hab))]
    by_cases h : x ij.1 = x ij.2 <;> simp [h]

private def adjacentTests {n : ℕ} (r : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => r ij.1 ij.2)

private theorem mem_adjacentTests {n : ℕ} (r : Fin n → Fin n → Prop)
    (ij : Fin n × Fin n) : ij ∈ adjacentTests r ↔ r ij.1 ij.2 := by
  simp [adjacentTests]

omit [Fintype C] in
/-- A partition generated by adjacent tests acts by coordinate
multiplication by its equality tensor. -/
theorem partitionProjection_apply_of_adjacentGenerators {n : ℕ}
    (represent : A →* Module.End ℂ (EuclideanSpace ℂ (Fin n → C)))
    (E : Fin n → Fin n → A)
    (refl : ∀ i, E i i = 1) (symm : ∀ i j, E i j = E j i)
    (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, (E i j * E j k) * E i k = E i j * E j k)
    (adjacent : ∀ i j : Fin n, i.val + 1 = j.val →
      ∀ v : EuclideanSpace ℂ (Fin n → C), ∀ x,
        (represent (E i j) v) x = if x i = x j then v x else 0)
    (r : Fin n → Fin n → Prop) (consecutive : ∀ i j, r i j → i.val + 1 = j.val)
    (v : EuclideanSpace ℂ (Fin n → C)) (x : Fin n → C) :
    (represent (partitionProjection E (Relation.EqvGen.setoid r)) v) x =
      partitionTensor (Relation.EqvGen.setoid r) x * v x := by
  rw [partitionProjection_eq_prod_generators E refl symm idem trans]
  let s := adjacentTests r
  change (represent (∏ ij ∈ s, E ij.1 ij.2) v) x =
    partitionTensor (Relation.EqvGen.setoid r) x * v x
  have coordinates : ∀ ij ∈ s, ∀ v : EuclideanSpace ℂ (Fin n → C), ∀ x,
      (represent (E ij.1 ij.2) v) x = if x ij.1 = x ij.2 then v x else 0 :=
    fun ij h => adjacent ij.1 ij.2 (consecutive ij.1 ij.2 ((mem_adjacentTests r ij).1 h))
  rw [product_apply_of_coordinate represent E s coordinates]
  have support : (∀ ij ∈ s, x ij.1 = x ij.2) ↔
      Relation.EqvGen.setoid r ≤ Setoid.ker x := by
    constructor
    · intro valid i j hij
      change Relation.EqvGen r i j at hij
      induction hij with
      | rel i j h => exact valid (i, j) ((mem_adjacentTests r (i, j)).2 h)
      | refl i => rfl
      | symm i j _ h => exact h.symm
      | trans i j k _ _ hi hj => exact hi.trans hj
    · intro valid ij mem
      exact valid (Relation.EqvGen.rel _ _ ((mem_adjacentTests r ij).1 mem))
  simp only [partitionTensor, support, ite_mul, one_mul, zero_mul]

end SymPlGH.CopyPartition
