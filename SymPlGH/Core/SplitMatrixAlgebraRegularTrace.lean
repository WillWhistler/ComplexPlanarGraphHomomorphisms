module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Data.Matrix.Basis
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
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
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The regular trace on a split matrix algebra

In the entry basis, left multiplication by a matrix acts
identically on each column. The trace contribution of each
block is its size times its ordinary matrix trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

private def blockEntries {K : Type*} [Field K] {r : ℕ} (d : Fin r → ℕ) :
    (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K) ≃ₗ[K]
      ((Σ i : Fin r, Fin (d i) × Fin (d i)) → K) where
  toFun A z := A z.1 z.2.1 z.2.2
  invFun f i := Matrix.of fun a b => f ⟨i, a, b⟩
  left_inv := by intro A; funext i; ext a b; rfl
  right_inv := by intro f; funext z; rcases z with ⟨i, a, b⟩; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem blockEntries_symm_single {K : Type*} [Field K] {r : ℕ} (d : Fin r → ℕ) (i : Fin r)
    (a b : Fin (d i)) :
    ((blockEntries d).symm (Pi.single (⟨i, a, b⟩ : Σ j : Fin r, Fin (d j) × Fin (d j))
      (1 : K))) i = Matrix.single a b 1 := by
  ext x y
  let f : (Σ j : Fin r, Fin (d j) × Fin (d j)) → K := Pi.single ⟨i, a, b⟩ 1
  change f ⟨i, x, y⟩ = Matrix.single a b (1 : K) x y
  simp [f, Pi.single_apply, Matrix.single, Sigma.mk.injEq, Prod.mk.injEq, eq_comm]

/-- The trace in the regular representation has one weight
equal to the matrix size for each split block. -/
theorem splitMatrixAlgebra_regularTrace_overField {K : Type*} [Field K] {r : ℕ} (d : Fin r → ℕ)
    (A : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K) :
    LinearMap.trace K _ (Algebra.lmul K _ A) = ∑ i, (d i : K) * (A i).trace := by
  let W := Σ i : Fin r, Fin (d i) × Fin (d i)
  let E := blockEntries (K := K) d
  let L := Algebra.lmul K _ A
  let b := Pi.basisFun K W
  have read (z : W) :
      LinearMap.toMatrix b b (E.conj L) z z = A z.1 z.2.1 z.2.1 := by
    rcases z with ⟨i, a, c⟩
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
    change (A i * ((blockEntries d).symm
      (Pi.single (⟨i, a, c⟩ : W) (1 : K)) i)) a c = _
    rw [blockEntries_symm_single, Matrix.mul_single_apply_same, mul_one]
  rw [← LinearMap.trace_conj' L E, LinearMap.trace_eq_matrix_trace K b]
  simp only [Matrix.trace, Matrix.diag, read]
  change (∑ z : (Σ i : Fin r, Fin (d i) × Fin (d i)), A z.1 z.2.1 z.2.1) = _
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

end SymPlGH.CopyPartition
