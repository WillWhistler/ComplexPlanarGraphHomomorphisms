module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic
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
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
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
# Kraus matrix units and the normalized partial trace

The matrix units on one tensor factor delete its off-diagonal
entries and average its diagonal entries, independently of the
other tensor factor.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The Kraus unit that acts on the second factor only. -/
def multiplicityMatrixUnit (u v : J) : Matrix (I × J) (I × J) ℂ :=
  (1 : Matrix I I ℂ) ⊗ₖ Matrix.single u v 1

private theorem multiplicityMatrixUnit_mul_apply
    (X : Matrix (I × J) (I × J) ℂ) (u v : J) (p q : I × J) :
    (multiplicityMatrixUnit (I := I) u v * X) p q =
      if p.2 = u then X (p.1,v) q else 0 := by
  rcases p with ⟨i,a⟩
  simp only [multiplicityMatrixUnit,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,Matrix.single_apply]
  by_cases side : a = u
  · subst a
    simp only [true_and,ite_true,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ different
      simp [Ne.symm different]
    · simp
  · simp [Ne.symm side,side]

private theorem mul_multiplicityMatrixUnit_adjoint_apply
    (X : Matrix (I × J) (I × J) ℂ) (u v : J) (p q : I × J) :
    (X * (multiplicityMatrixUnit (I := I) u v)ᴴ) p q =
      if q.2 = u then X p (q.1,v) else 0 := by
  have read := congrArg star (multiplicityMatrixUnit_mul_apply Xᴴ u v q p)
  by_cases same : q.2 = u
  · rw [ite_eq_left same]
    simpa only [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,ite_eq_left same,star_star] using read
  · rw [ite_eq_right same]
    simpa only [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,ite_eq_right same,star_zero] using read

/-- The normalized partial trace tensored with the identity
on the traced factor. -/
noncomputable def normalizedSecondPartialTrace (X : Matrix (I × J) (I × J) ℂ) :
    Matrix (I × J) (I × J) ℂ :=
  (Fintype.card J : ℂ)⁻¹ •
    (Matrix.of fun i j : I => ∑ z : J, X (i,z) (j,z)) ⊗ₖ (1 : Matrix J J ℂ)

/-- The averaged multiplicity Kraus sum is the partial trace. -/
theorem sum_multiplicityKraus_eq_partialTrace
    (X : Matrix (I × J) (I × J) ℂ) :
    (Fintype.card J : ℂ)⁻¹ •
      (∑ u : J, ∑ v : J, multiplicityMatrixUnit (I := I) u v *
        (X * (multiplicityMatrixUnit (I := I) u v)ᴴ)) = normalizedSecondPartialTrace X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [normalizedSecondPartialTrace,Matrix.smul_apply,smul_eq_mul,
    Matrix.kronecker_apply,Matrix.of_apply,Matrix.one_apply,Matrix.sum_apply,
    multiplicityMatrixUnit_mul_apply]
  congr 1
  simp only [mul_multiplicityMatrixUnit_adjoint_apply]
  rw [Finset.sum_eq_single a]
  · by_cases same : a = b
    · subst b
      simp
    · simp [same,Ne.symm same]
  · intro u _ different
    simp [Ne.symm different]
  · simp

end SymPlGH
