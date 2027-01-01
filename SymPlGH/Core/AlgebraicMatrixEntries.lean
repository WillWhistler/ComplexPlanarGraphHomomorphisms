module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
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
# Closure rules for algebraic matrix entries

Complex numbers algebraic over `ℚ` form a subfield closed under conjugation. Matrices whose
entries are algebraic are therefore closed under sums, products, Kronecker products, reindexing,
conjugate transposes and finite products of square matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.AlgEntries

open Matrix
open scoped Kronecker

/-- A finite sum of algebraic numbers is algebraic. -/
theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun i hi =>
    mem_algebraicClosure_iff.mpr (h i hi))

/-- The complex conjugate of an algebraic number is algebraic. -/
theorem star {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (starRingEnd ℂ z) :=
  h.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

/-- A conditional choice between two algebraic numbers is algebraic. -/
theorem ite (p : Prop) [Decidable p] {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (if p then a else b) := by
  split
  · exact ha
  · exact hb

/-- The values `1` and `0` of an indicator are algebraic. -/
theorem indicator (p : Prop) [Decidable p] : IsAlgebraic ℚ (if p then (1 : ℂ) else 0) :=
  ite p isAlgebraic_one isAlgebraic_zero

/-- The product of two matrices with algebraic entries has algebraic entries. -/
theorem mul {X Y Z : Type*} [Fintype Y] {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) :
    ∀ i j, IsAlgebraic ℚ ((M * N) i j) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum _ _ fun s _ => (hM i s).mul (hN s j)

/-- The identity matrix has algebraic entries. -/
theorem one {X : Type*} [DecidableEq X] : ∀ i j, IsAlgebraic ℚ ((1 : Matrix X X ℂ) i j) :=
  fun i j => by
    rw [Matrix.one_apply]
    exact indicator _

/-- The Kronecker product of two matrices with algebraic entries has algebraic entries. -/
theorem kronecker {X Y U W : Type*} {M : Matrix X Y ℂ} {N : Matrix U W ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) :
    ∀ i j, IsAlgebraic ℚ ((M ⊗ₖ N) i j) := fun i j => (hM i.1 j.1).mul (hN i.2 j.2)

/-- The conjugate transpose of a matrix with algebraic entries has algebraic entries. -/
theorem conjTranspose {X Y : Type*} {M : Matrix X Y ℂ} (hM : ∀ i j, IsAlgebraic ℚ (M i j)) :
    ∀ i j, IsAlgebraic ℚ (Mᴴ i j) := fun i j => star (hM j i)

/-- Every submatrix of a matrix with algebraic entries has algebraic entries. -/
theorem submatrix {X Y U W : Type*} {M : Matrix X Y ℂ} (hM : ∀ i j, IsAlgebraic ℚ (M i j))
    (e : U → X) (d : W → Y) : ∀ i j, IsAlgebraic ℚ (M.submatrix e d i j) := fun i j => hM (e i) (d j)

/-- A matrix with algebraic entries maps a vector with algebraic entries to one with algebraic
    entries. -/
theorem mulVec {X Y : Type*} [Fintype Y] {M : Matrix X Y ℂ} {v : Y → ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (hv : ∀ j, IsAlgebraic ℚ (v j)) :
    ∀ i, IsAlgebraic ℚ ((M *ᵥ v) i) := fun i => by
  rw [Matrix.mulVec, dotProduct]
  exact sum _ _ fun j _ => (hM i j).mul (hv j)

/-- A product of square matrices with algebraic entries has algebraic entries. -/
theorem list_prod {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ L : List (Matrix X X ℂ), (∀ M ∈ L, ∀ i j, IsAlgebraic ℚ (M i j)) →
      ∀ i j, IsAlgebraic ℚ (L.prod i j)
  | [], _ => by rw [List.prod_nil]; exact one
  | M :: L, h => by
    rw [List.prod_cons]
    exact mul (h M (List.mem_cons_self ..)) (list_prod L fun N hN => h N (List.mem_cons_of_mem _ hN))

end SymPlGH.AlgEntries
