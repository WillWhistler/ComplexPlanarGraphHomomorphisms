module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basis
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
# Rectangular intertwiners of a full matrix factor

Matrix units on the common first factor force every off-diagonal
block to vanish and all diagonal blocks to have the same read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {X A B : Type*} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Trace the common host in the first tensor position, retaining
the independent source and target coordinate types. -/
def traceFirstFactor (M : Matrix (X × B) (X × A) ℂ) : Matrix B A ℂ :=
  Matrix.of fun b a => ∑ x, M (x,b) (x,a)

omit [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- The partial trace over the first factor sums the diagonal entries in that factor. -/
theorem traceFirstFactor_apply (M : Matrix (X × B) (X × A) ℂ) (b : B) (a : A) :
    traceFirstFactor M b a = ∑ x, M (x,b) (x,a) := rfl

omit [Fintype A] [DecidableEq A] in
private theorem matrixHostUnit_left (M : Matrix (X × B) (X × A) ℂ) (i j x y : X) (b : B) (a : A) :
    (((Matrix.single i j (1 : ℂ)) ⊗ₖ (1 : Matrix B B ℂ)) * M) (x,b) (y,a) =
      if x = i then M (j,b) (y,a) else 0 := by
  by_cases row : x = i
  · subst x
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.single_apply,
      Matrix.one_apply,ite_mul, mul_ite,eq_comm (a := b)]
  · simp [Matrix.mul_apply,Ne.symm row,row]

omit [Fintype B] [DecidableEq B] in
private theorem matrixHostUnit_right (M : Matrix (X × B) (X × A) ℂ) (i j x y : X) (b : B) (a : A) :
    (M * ((Matrix.single i j (1 : ℂ)) ⊗ₖ (1 : Matrix A A ℂ))) (x,b) (y,a) =
      if y = j then M (x,b) (i,a) else 0 := by
  by_cases col : y = j
  · subst y
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.single_apply,Matrix.one_apply,mul_ite]
  · simp [Matrix.mul_apply,Ne.symm col,col]

/-- A rectangular map commuting with every operator on the host is
the identity on the host tensored with its normalized host trace. -/
theorem matrixHostCentralizer_eq [Nonempty X] (M : Matrix (X × B) (X × A) ℂ)
    (commutes : ∀ N : Matrix X X ℂ, (N ⊗ₖ (1 : Matrix B B ℂ)) * M = M * (N ⊗ₖ (1 : Matrix A A ℂ))) :
    M = (1 : Matrix X X ℂ) ⊗ₖ ((Fintype.card X : ℂ)⁻¹ • traceFirstFactor M) := by
  have test (i j x y : X) (b : B) (a : A) :
      (if x = i then M (j,b) (y,a) else 0) = if y = j then M (x,b) (i,a) else 0 := by
    rw [← matrixHostUnit_left,← matrixHostUnit_right,commutes]
  ext ⟨x,b⟩ ⟨y,a⟩
  rw [Matrix.kronecker_apply,Matrix.one_apply]
  by_cases same : x = y
  · subst y
    have diag (z : X) : M (z,b) (z,a) = M (x,b) (x,a) := by
      simpa only [ite_true] using test x z x z b a
    have live : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [traceFirstFactor_apply, diag, nsmul_eq_mul, live]
  · have off : M (x,b) (y,a) = 0 := by
      simpa only [ite_true,ite_eq_right (Ne.symm same)] using test x x x y b a
    simp [same,off]

end SymPlGH.CopyPartition
