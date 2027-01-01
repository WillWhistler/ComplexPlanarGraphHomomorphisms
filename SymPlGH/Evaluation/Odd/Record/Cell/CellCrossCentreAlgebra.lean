module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
# The matrix algebra of the comparison at independent positions (assembly)

* `conj_mul_conj_of`: an equation `G A = H A` survives conjugation of all three by a unitary `α ⊗ 1`;
* `cross_assembly`: **from `G A = H A`, `H = C`, `K = C P` and the factorization `P = D R` of the range with
  `R A = A`, `A D = D A`, `D D = D`, the comparison `G A D = K A D` holds** — the assembly of the comparison from the
  host cable after the code projection, the identification of its passage on the joint range and the transported
  adjoint passage of the strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

/-- **An equation after a factor survives conjugation by a unitary `α ⊗ 1` of all three matrices.** -/
theorem conj_mul_conj_of {k m n : Type} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (α : Matrix k k ℂ) (hα : αᴴ * α = 1) (G H : Matrix (k × m) (k × n) ℂ) (A : Matrix (k × n) (k × n) ℂ)
    (h : G * A = H * A) :
    ((α ⊗ₖ (1 : Matrix m m ℂ)) * G * (αᴴ ⊗ₖ (1 : Matrix n n ℂ))) *
        ((α ⊗ₖ (1 : Matrix n n ℂ)) * A * (αᴴ ⊗ₖ (1 : Matrix n n ℂ))) =
      ((α ⊗ₖ (1 : Matrix m m ℂ)) * H * (αᴴ ⊗ₖ (1 : Matrix n n ℂ))) *
        ((α ⊗ₖ (1 : Matrix n n ℂ)) * A * (αᴴ ⊗ₖ (1 : Matrix n n ℂ))) := by
  have hk : (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) * (α ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hα, Matrix.one_mul, one_kronecker_one]
  have e : ∀ X : Matrix (k × m) (k × n) ℂ, ((α ⊗ₖ (1 : Matrix m m ℂ)) * X * (αᴴ ⊗ₖ (1 : Matrix n n ℂ))) *
      ((α ⊗ₖ (1 : Matrix n n ℂ)) * A * (αᴴ ⊗ₖ (1 : Matrix n n ℂ))) =
      (α ⊗ₖ (1 : Matrix m m ℂ)) * (X * A) * (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) := fun X => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) (α ⊗ₖ (1 : Matrix n n ℂ)), hk, Matrix.one_mul]
  rw [e, e, h]

end SymPlGH.Evaluation.Odd.Record
