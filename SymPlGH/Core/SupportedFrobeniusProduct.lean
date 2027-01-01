module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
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
# Restricting a special dagger Frobenius product to a projection

A self-adjoint projection absorbed through multiplication from
either input restricts multiplication and the unit to its supported
space. The Frobenius and specialness laws restrict with them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)

/-- Multiply the first two inputs of a right-associated triple. -/
def multiplyFirstPair (m : Matrix X (X × X) ℂ) :
    Matrix (X × X) (X × (X × X)) ℂ :=
  (m ⊗ₖ I).submatrix id (Equiv.prodAssoc X X X).symm

/-- Place a unit before the given input. -/
def insertLeftUnit (η : Matrix X Unit ℂ) : Matrix (X × X) X ℂ :=
  (η ⊗ₖ I).submatrix id (fun i => ((), i))

/-- Place a unit after the given input. -/
def insertRightUnit (η : Matrix X Unit ℂ) : Matrix (X × X) X ℂ :=
  (I ⊗ₖ η).submatrix id (fun i => (i, ()))

/-- Frobenius equations in ambient matrix coordinates. The
projection is the identity on the represented space. -/
structure SpecialDaggerFrobeniusMatrix (m : Matrix X (X × X) ℂ)
    (η : Matrix X Unit ℂ) (P : Matrix X X ℂ) : Prop where
  leftUnit : m * insertLeftUnit η = P
  rightUnit : m * insertRightUnit η = P
  assoc : m * multiplyFirstPair m = m * (I ⊗ₖ m)
  special : m * mᴴ = P
  frobenius : mᴴ * m = multiplyFirstPair m * (I ⊗ₖ m)ᴴ

private theorem multiplyFirstPair_mul (P : Matrix X X ℂ) (m : Matrix X (X × X) ℂ) :
    multiplyFirstPair (P * m) = (P ⊗ₖ I) * multiplyFirstPair m := by
  unfold multiplyFirstPair
  have comp := Matrix.submatrix_mul_equiv (P ⊗ₖ I) (m ⊗ₖ I) id
    (Equiv.refl (X × X)) (Equiv.prodAssoc X X X).symm
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.mul_one] using comp.symm

private theorem insertLeftUnit_mul (P : Matrix X X ℂ) (η : Matrix X Unit ℂ) :
    insertLeftUnit (P * η) = (P ⊗ₖ I) * insertLeftUnit η := by
  unfold insertLeftUnit
  have comp := Matrix.submatrix_mul_equiv (P ⊗ₖ I) (η ⊗ₖ I) id (Equiv.refl (X × X))
    (fun i : X => ((), i))
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.mul_one] using comp.symm

private theorem insertRightUnit_mul (P : Matrix X X ℂ) (η : Matrix X Unit ℂ) :
    insertRightUnit (P * η) = (I ⊗ₖ P) * insertRightUnit η := by
  unfold insertRightUnit
  have comp := Matrix.submatrix_mul_equiv (I ⊗ₖ P) (I ⊗ₖ η) id (Equiv.refl (X × X))
    (fun i : X => (i, ()))
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.mul_one] using comp.symm

/-- The projected multiplication and unit satisfy all the
special dagger Frobenius equations with identity P. -/
theorem specialDaggerFrobeniusMatrix_project
    (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) (P : Matrix X X ℂ)
    (base : SpecialDaggerFrobeniusMatrix m η I)
    (adjoint : Pᴴ = P) (idempotent : P * P = P)
    (left : m * (P ⊗ₖ I) = P * m)
    (right : m * (I ⊗ₖ P) = P * m) :
    SpecialDaggerFrobeniusMatrix (P * m) (P * η) P := by
  have keepsLeft : (P * m) * (P ⊗ₖ I) = P * m := by
    rw [Matrix.mul_assoc, left, ← Matrix.mul_assoc, idempotent]
  have keepsRight : (P * m) * (I ⊗ₖ P) = P * m := by
    rw [Matrix.mul_assoc, right, ← Matrix.mul_assoc, idempotent]
  have respectRight : I ⊗ₖ (P * m) = (I ⊗ₖ P) * (I ⊗ₖ m) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have adjLeft : (P ⊗ₖ I) * mᴴ = mᴴ * P := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, adjoint,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [insertLeftUnit_mul, ← Matrix.mul_assoc, keepsLeft, Matrix.mul_assoc,
      base.leftUnit, Matrix.mul_one]
  · rw [insertRightUnit_mul, ← Matrix.mul_assoc, keepsRight, Matrix.mul_assoc,
      base.rightUnit, Matrix.mul_one]
  · rw [multiplyFirstPair_mul, respectRight, ← Matrix.mul_assoc (P * m),
      ← Matrix.mul_assoc (P * m), keepsLeft, keepsRight, Matrix.mul_assoc,
      Matrix.mul_assoc, base.assoc]
  · calc
      _ = P * (m * mᴴ) * P := by simp only [Matrix.conjTranspose_mul, adjoint, Matrix.mul_assoc]
      _ = _ := by rw [base.special, Matrix.mul_one, idempotent]
  · calc
      (P * m)ᴴ * (P * m) = mᴴ * ((P * P) * m) := by
        simp only [Matrix.conjTranspose_mul, adjoint, Matrix.mul_assoc]
      _ = mᴴ * (P * m) := by rw [idempotent]
      _ = (P ⊗ₖ I) * (mᴴ * m) * (I ⊗ₖ P) := by
        rw [← Matrix.mul_assoc (P ⊗ₖ I), adjLeft, Matrix.mul_assoc _ m, right]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P, idempotent]
      _ = multiplyFirstPair (P * m) * (I ⊗ₖ (P * m))ᴴ := by
        simp only [base.frobenius, multiplyFirstPair_mul, respectRight, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adjoint, Matrix.mul_assoc]

/-- Absorption from both inputs confines the product to the tensor
square of the supported space. -/
theorem projectedProduct_tensorSupport
    (m : Matrix X (X × X) ℂ) (P : Matrix X X ℂ)
    (idempotent : P * P = P)
    (left : m * (P ⊗ₖ I) = P * m)
    (right : m * (I ⊗ₖ P) = P * m) :
    (P * m) * (P ⊗ₖ P) = P * m := by
  have split : P ⊗ₖ P = (P ⊗ₖ I) * (I ⊗ₖ P) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [split, ← Matrix.mul_assoc, Matrix.mul_assoc P, left, ← Matrix.mul_assoc P, idempotent,
    Matrix.mul_assoc, right, ← Matrix.mul_assoc, idempotent]

end SymPlGH.CopyPartition
