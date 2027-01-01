module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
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
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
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
# Unitary rectangular matrices

A complex matrix `A : Matrix m n ℂ` is unitary when `Aᴴ A = 1` and `A Aᴴ = 1`. Unitary matrices are closed under
Kronecker products (`unitary_kron`), products (`unitary_mul`), conjugate transposes (`unitary_conjTranspose`) and
reindexing the rows by a bijection (`unitary_submatrix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces.Pair

open Matrix
open scoped Kronecker

/-- The Kronecker product of unitary matrices is unitary. -/
theorem unitary_kron {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
    [DecidableEq n] [DecidableEq m'] [DecidableEq n'] {A : Matrix m n ℂ} {B : Matrix m' n' ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 ∧ (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hA.1, hA.2, hB.1, hB.2,
    one_kronecker_one, one_kronecker_one]
  exact ⟨rfl, rfl⟩

/-- The product of unitary matrices is unitary. -/
theorem unitary_mul {m n o : Type*} [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n]
    [DecidableEq o] {A : Matrix m n ℂ} {B : Matrix n o ℂ}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) :
    (A * B)ᴴ * (A * B) = 1 ∧ (A * B) * (A * B)ᴴ = 1 := by
  rw [conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA.1, Matrix.one_mul, hB.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.2, Matrix.one_mul, hA.2]

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem unitary_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℂ} (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) : Aᴴᴴ * Aᴴ = 1 ∧ Aᴴ * Aᴴᴴ = 1 := by
  rw [conjTranspose_conjTranspose]; exact ⟨hA.2, hA.1⟩

/-- Reindexing the rows of a unitary matrix along an equivalence gives a unitary matrix. -/
theorem unitary_submatrix {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n] [DecidableEq m] [DecidableEq m']
    [DecidableEq n] {A : Matrix m n ℂ} (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (e : m' ≃ m) :
    (A.submatrix e id)ᴴ * A.submatrix e id = 1 ∧ A.submatrix e id * (A.submatrix e id)ᴴ = 1 := by
  rw [conjTranspose_submatrix]
  constructor
  · rw [Matrix.submatrix_mul_equiv Aᴴ A id e id, hA.1, Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul A Aᴴ (⇑e) id (⇑e) Function.bijective_id, hA.2, Matrix.submatrix_one_equiv]

end SymPlGH.Decision.Spaces.Pair
