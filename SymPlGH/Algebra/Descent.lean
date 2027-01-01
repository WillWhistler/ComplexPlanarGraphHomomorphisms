module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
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
# Descent of linear relations along a field embedding

A matrix over a field `K` that is a complex combination of finitely many matrices over `K`, after an
embedding `φ : K → ℂ`, is a `K`-combination of them (`mem_span_of_map_eq_sum`): a `K`-linear functional
separating it from their span would, read through `φ`, separate the complex relation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra

open Matrix

variable {K : Type} [Field K] (φ : K →+* ℂ) {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- A linear form on matrices is determined by its values on the matrix units. -/
theorem dual_apply_matrix (l : Module.Dual K (Matrix m n K)) (M : Matrix m n K) :
    l M = ∑ y, ∑ x, M y x * l (Matrix.single y x 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [show Matrix.single y x (M y x) = M y x • Matrix.single y x (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- **Descent**: a `K`-matrix that is a complex combination of `K`-matrices after `φ` lies in their
`K`-span. -/
theorem mem_span_of_map_eq_sum (f : Matrix m n K) (g : ι → Matrix m n K) (z : ι → ℂ)
    (h : f.map φ = ∑ i, z i • (g i).map φ) : f ∈ Submodule.span K (Set.range g) := by
  by_contra hf
  obtain ⟨l, hl, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hf inferInstance
  have hg : ∀ i, l (g i) = 0 := by
    intro i
    have : l (g i) ∈ (Submodule.span K (Set.range g)).map l :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [hmap] at this
    exact (Submodule.mem_bot K).1 this
  apply hl
  apply φ.injective
  rw [map_zero, dual_apply_matrix l f]
  have key : ∀ M : Matrix m n K, φ (l M) = ∑ y, ∑ x, M.map φ y x * φ (l (Matrix.single y x 1)) := by
    intro M
    rw [dual_apply_matrix l M]
    simp [map_sum, map_mul]
  rw [← dual_apply_matrix l f, key f, h]
  have e : ∀ y x, (∑ i, z i • (g i).map φ) y x * φ (l (Matrix.single y x 1)) =
      ∑ i, z i * ((g i).map φ y x * φ (l (Matrix.single y x 1))) := by
    intro y x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  have swap3' : ∀ F : m → n → ι → ℂ, (∑ y, ∑ x, ∑ i, F y x i) = ∑ y, ∑ i, ∑ x, F y x i := by
    intro F
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [swap3']
  refine Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => ?_)
  have hk := key (g i)
  rw [hg i, map_zero] at hk
  calc (∑ y, ∑ x, z i * ((g i).map φ y x * φ (l (Matrix.single y x 1))))
      = z i * ∑ y, ∑ x, (g i).map φ y x * φ (l (Matrix.single y x 1)) := by
        simp only [Finset.mul_sum]
    _ = 0 := by rw [← hk, mul_zero]

end SymPlGH.Algebra
