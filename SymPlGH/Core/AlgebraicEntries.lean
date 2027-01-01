module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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

A complex matrix has algebraic entries when every entry is algebraic over the rationals. The property
passes to products, Kronecker products, conjugate transposes and submatrices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical Matrix Kronecker ComplexConjugate

variable {X Y U W : Type}

/-- Entries are algebraic over the rationals in the given matrix basis. -/
def HasAlgebraicEntries (M : Matrix X Y ℂ) : Prop := ∀ i j, IsAlgebraic ℚ (M i j)

namespace HasAlgebraicEntries

/-- The product of matrices with algebraic entries has algebraic entries. -/
lemma mul [Fintype U] {M : Matrix X U ℂ} {N : Matrix U Y ℂ}
    (left : HasAlgebraicEntries M) (right : HasAlgebraicEntries N) : HasAlgebraicEntries (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun s _ =>
    mem_algebraicClosure_iff.mpr ((left i s).mul (right s j)))

/-- The Kronecker product of matrices with algebraic entries has algebraic entries. -/
lemma kronecker {M : Matrix X Y ℂ} {N : Matrix U W ℂ}
    (left : HasAlgebraicEntries M) (right : HasAlgebraicEntries N) : HasAlgebraicEntries (M ⊗ₖ N) :=
  fun i j => (left i.1 j.1).mul (right i.2 j.2)

/-- The conjugate of an algebraic number is algebraic. -/
lemma star_entry {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (star z) := by
  change IsAlgebraic ℚ (conj z)
  exact h.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

/-- The conjugate transpose of a matrix with algebraic entries has algebraic entries. -/
lemma conjTranspose {M : Matrix X Y ℂ} (h : HasAlgebraicEntries M) : HasAlgebraicEntries Mᴴ :=
  fun j i => star_entry (h i j)

/-- Every submatrix of a matrix with algebraic entries has algebraic entries. -/
lemma submatrix {M : Matrix X Y ℂ} (h : HasAlgebraicEntries M) (e : U → X) (d : W → Y) :
    HasAlgebraicEntries (M.submatrix e d) := fun i j => h (e i) (d j)

end HasAlgebraicEntries

end SymPlGH
