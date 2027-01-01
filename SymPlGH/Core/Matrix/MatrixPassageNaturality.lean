module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Naturality for a matrix passage

A cable operator is natural with respect to a carrier passage if
it can be applied on either side of the passage. The endomorphisms
satisfying this equation form an algebra.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V W Y : Type*} [Fintype U] [Fintype V] [Fintype W] [Fintype Y] [DecidableEq Y]

/-- Apply a cable operator on either side of a carrier passage. -/
def MatrixPassNatural (source : Matrix (Y × U) (U × Y) ℂ)
    (target : Matrix (Y × V) (V × Y) ℂ) (M : Matrix V U ℂ) : Prop :=
  target * (M ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * source

namespace MatrixPassNatural

local notation "I" => (1 : Matrix Y Y ℂ)

omit [Fintype W] in
/-- The zero operator is natural for every pair of passages. -/
theorem zero {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ} :
    MatrixPassNatural source target 0 := by
  unfold MatrixPassNatural
  rw [Matrix.zero_kronecker, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype W] in
/-- Natural operators are closed under addition. -/
theorem add {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ}
    {M N : Matrix V U ℂ} (left : MatrixPassNatural source target M)
    (right : MatrixPassNatural source target N) :
    MatrixPassNatural source target (M + N) := by
  unfold MatrixPassNatural at *
  rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, left, right]

omit [Fintype W] in
/-- Natural operators are closed under scalar multiplication. -/
theorem smul {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (value : ℂ) (natural : MatrixPassNatural source target M) :
    MatrixPassNatural source target (value • M) := by
  unfold MatrixPassNatural at *
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, natural]

omit [Fintype V] [Fintype W] in
/-- The identity is natural for a passage and itself. -/
theorem one [DecidableEq U] (pass : Matrix (Y × U) (U × Y) ℂ) :
    MatrixPassNatural pass pass 1 := by
  unfold MatrixPassNatural
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- Composites of natural operators are natural. -/
theorem mul {source : Matrix (Y × U) (U × Y) ℂ} {middle : Matrix (Y × V) (V × Y) ℂ}
    {target : Matrix (Y × W) (W × Y) ℂ} {M : Matrix W V ℂ} {N : Matrix V U ℂ}
    (first : MatrixPassNatural middle target M) (second : MatrixPassNatural source middle N) :
    MatrixPassNatural source target (M * N) := by
  unfold MatrixPassNatural at *
  have left : (M * N) ⊗ₖ I = (M ⊗ₖ I) * (N ⊗ₖ I) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have right : I ⊗ₖ (M * N) = (I ⊗ₖ M) * (I ⊗ₖ N) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [left, right, ← Matrix.mul_assoc, first, Matrix.mul_assoc, second, ← Matrix.mul_assoc]

omit [Fintype W] in
/-- The adjoint of a natural operator is natural for the reversed passages. -/
theorem adjoint [DecidableEq U] [DecidableEq V]
    {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ}
    (natural : MatrixPassNatural source target M)
    (sourceUnitary : source * sourceᴴ = 1) (targetUnitary : targetᴴ * target = 1) :
    MatrixPassNatural target source Mᴴ := by
  have reflected : (Mᴴ ⊗ₖ I) * targetᴴ = sourceᴴ * (I ⊗ₖ Mᴴ) := by
    unfold MatrixPassNatural at natural
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose natural
  unfold MatrixPassNatural
  calc
    _ = source * ((Mᴴ ⊗ₖ I) * targetᴴ) * target := by
      rw [Matrix.mul_assoc source, Matrix.mul_assoc (Mᴴ ⊗ₖ I), targetUnitary, Matrix.mul_one]
    _ = _ := by
      rw [reflected, ← Matrix.mul_assoc source, sourceUnitary, Matrix.one_mul]

end MatrixPassNatural

omit [Fintype V] [Fintype W] in
/-- The endomorphisms natural for a fixed passage. -/
def naturalPassageAlgebra [DecidableEq U] (pass : Matrix (Y × U) (U × Y) ℂ) :
    Subalgebra ℂ (Matrix U U ℂ) where
  carrier := {M | MatrixPassNatural pass pass M}
  mul_mem' := fun p q => p.mul q
  one_mem' := MatrixPassNatural.one pass
  add_mem' := fun p q => p.add q
  zero_mem' := MatrixPassNatural.zero
  algebraMap_mem' := by
    intro value
    rw [Algebra.algebraMap_eq_smul_one]
    exact (MatrixPassNatural.one pass).smul value

end SymPlGH.CopyPartition
