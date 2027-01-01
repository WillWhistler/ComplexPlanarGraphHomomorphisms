module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Complex.Basic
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
# A passage compressed by orthonormal coordinates whose range it preserves is unitary (Lemma 13.19)

Lemma 13.19, Lemma 13.28 (the cable transports the regular pattern).

For a unitary passage `c : Y × T → T × Y` and orthonormal coordinates `J : Matrix T K` (`Jᴴ J = 1`, `K` any finite
type) whose range projection `J Jᴴ` commutes with `c`, the compressed passage `(1 ⊗ Jᴴ) c (J ⊗ 1)` is unitary
(`compressedPass_unitary`). The passage of the frame through a carrier on the coordinates of the regular range
(`compPass_unitary`) is its instance at the cable of the frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix
open scoped Kronecker

/-- **A passage compressed by an isometry whose range it preserves is unitary**: for a unitary passage `c` and
orthonormal coordinates `J` (`Jᴴ J = 1`, of any type) whose range projection commutes with `c`, the compression
`(1 ⊗ Jᴴ) c (J ⊗ 1)` is unitary. -/
theorem compressedPass_unitary {Y T K : Type*} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T] [Fintype K]
    [DecidableEq K] (c : Matrix (Y × T) (T × Y) ℂ) (J : Matrix T K ℂ) (iso : Jᴴ * J = 1)
    (cu : cᴴ * c = 1 ∧ c * cᴴ = 1)
    (comm : c * ((J * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (J * Jᴴ)) * c) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * c * (J ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ *
        (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * c * (J ⊗ₖ (1 : Matrix Y Y ℂ))) = 1 ∧
      (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * c * (J ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * c * (J ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ = 1 := by
  set A : Matrix (Y × K) (Y × T) ℂ := (1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ with hA
  set B : Matrix (T × Y) (K × Y) ℂ := J ⊗ₖ (1 : Matrix Y Y ℂ) with hB
  have AA : Aᴴ * A = (1 : Matrix Y Y ℂ) ⊗ₖ (J * Jᴴ) := by
    rw [hA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have AA' : A * Aᴴ = 1 := by
    rw [hA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have BB : B * Bᴴ = (J * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [hB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have BB' : Bᴴ * B = 1 := by
    rw [hB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      iso, Matrix.one_kronecker_one]
  have commAdj : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ := by
    have := congrArg Matrix.conjTranspose comm
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at this
    exact this.symm
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc Bᴴ * (cᴴ * Aᴴ) * (A * c * B) = Bᴴ * (cᴴ * (Aᴴ * A)) * c * B := by
          simp only [Matrix.mul_assoc]
      _ = Bᴴ * (B * Bᴴ) * (cᴴ * c) * B := by
          rw [AA, commAdj, ← BB]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [cu.1, Matrix.mul_one, ← Matrix.mul_assoc, BB', Matrix.one_mul, BB']
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc A * c * B * (Bᴴ * (cᴴ * Aᴴ)) = A * (c * (B * Bᴴ)) * cᴴ * Aᴴ := by
          simp only [Matrix.mul_assoc]
      _ = A * (Aᴴ * A) * (c * cᴴ) * Aᴴ := by
          rw [BB, comm, ← AA]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [cu.2, Matrix.mul_one, ← Matrix.mul_assoc, AA', Matrix.one_mul, AA']

end SymPlGH.Evaluation.Frames.CodeFamily
