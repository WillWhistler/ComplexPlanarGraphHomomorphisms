module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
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
# Matrices with algebraic entries

Theorem 15.22 (the changes of basis of the coordinates have algebraic
entries, from eigenvectors of algebraic matrices). the closure facts: algebraic complex numbers form
a subfield closed under conjugation and under roots of polynomial equations `z^k = w`, so sums,
products, adjoints and powers of matrices with algebraic entries have algebraic entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix

/-- The algebraic numbers in `ℂ`. -/
abbrev algNum : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- Membership in the algebraic numbers. -/
theorem mem_algNum {z : ℂ} : z ∈ algNum ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

/-- The conjugate of an algebraic number is algebraic. -/
theorem star_mem_algNum {z : ℂ} (h : z ∈ algNum) : star z ∈ algNum :=
  mem_algNum.mpr ((mem_algNum.mp h).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)

/-- A number with an algebraic positive power is algebraic. -/
theorem mem_algNum_of_pow {z : ℂ} {k : ℕ} (hk : 0 < k) (h : z ^ k ∈ algNum) : z ∈ algNum :=
  mem_algNum.mpr (IsAlgebraic.of_pow hk (mem_algNum.mp h))

/-- Roots of unity are algebraic. -/
theorem mem_algNum_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 0 < k) (h : z ^ k = 1) : z ∈ algNum :=
  mem_algNum_of_pow hk (by rw [h]; exact one_mem _)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A matrix with algebraic entries. -/
def AlgMat (X : Matrix n n ℂ) : Prop := ∀ a b, X a b ∈ algNum

/-- The identity matrix has algebraic entries. -/
theorem algMat_one : AlgMat (1 : Matrix n n ℂ) := by
  intro a b
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- Products of matrices with algebraic entries have algebraic entries. -/
theorem AlgMat.mul {X Y : Matrix n n ℂ} (hX : AlgMat X) (hY : AlgMat Y) : AlgMat (X * Y) := by
  intro a b
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX a k) (hY k b)

/-- Sums of matrices with algebraic entries have algebraic entries. -/
theorem AlgMat.add {X Y : Matrix n n ℂ} (hX : AlgMat X) (hY : AlgMat Y) : AlgMat (X + Y) :=
  fun a b => add_mem (hX a b) (hY a b)

/-- Algebraic multiples of matrices with algebraic entries have algebraic entries. -/
theorem AlgMat.smul {X : Matrix n n ℂ} (hX : AlgMat X) {c : ℂ} (hc : c ∈ algNum) :
    AlgMat (c • X) := fun a b => by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_mem hc (hX a b)

/-- Powers of matrices with algebraic entries have algebraic entries. -/
theorem AlgMat.pow {X : Matrix n n ℂ} (hX : AlgMat X) (k : ℕ) : AlgMat (X ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact algMat_one
  | succ k ih => rw [pow_succ]; exact ih.mul hX

/-- Adjoints of matrices with algebraic entries have algebraic entries. -/
theorem AlgMat.conjTranspose {X : Matrix n n ℂ} (hX : AlgMat X) : AlgMat Xᴴ :=
  fun a b => by rw [conjTranspose_apply]; exact star_mem_algNum (hX b a)

/-- Finite sums of matrices with algebraic entries have algebraic entries. -/
theorem algMat_sum {ι : Type} (s : Finset ι) (X : ι → Matrix n n ℂ) (h : ∀ i ∈ s, AlgMat (X i)) :
    AlgMat (∑ i ∈ s, X i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact sum_mem fun i hi => h i hi a b

/-- A matrix all of whose entries are algebraic over `ℚ` has algebraic entries. -/
theorem algMat_of_isAlgebraic {X : Matrix n n ℂ} (h : ∀ a b, IsAlgebraic ℚ (X a b)) : AlgMat X :=
  fun a b => mem_algNum.mpr (h a b)

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
