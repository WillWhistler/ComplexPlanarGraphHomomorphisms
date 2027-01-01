module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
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
# Columns `w ↦ w ⊗ n` (coordinates of the action of one element)

For a vector `n` of a factor `κ`, `kronCol ι n : ι → ι × κ` is `w ↦ w ⊗ n`: a map `f : ι ⊗ κ → ι'`
evaluated at `n` is `f * kronCol ι n` (`mul_kronCol_apply`); its partial trace against `R` is a
trace (`trace_flatAct_eq`); and `kronCol` intertwines the factors (`kron_one_mul_kronCol`,
`kron_mul_kronCol`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix
open scoped Kronecker

/-- The column `w ↦ w ⊗ n` of a vector `n`. -/
def kronCol (ι : Type) {κ : Type} [DecidableEq ι] (n : Matrix κ Unit ℂ) : Matrix (ι × κ) ι ℂ :=
  Matrix.of fun p w => if p.1 = w then n p.2 () else 0

/-- The basis column at `ν`. -/
def basisCol {κ : Type} [DecidableEq κ] (ν : κ) : Matrix κ Unit ℂ :=
  Matrix.of fun k _ => if k = ν then 1 else 0

/-- Entries of `f` times the column of `n`. -/
theorem mul_kronCol_apply {ι κ ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : Matrix ι' (ι × κ) ℂ) (n : Matrix κ Unit ℂ) (a : ι') (w : ι) :
    (f * kronCol ι n) a w = ∑ k, f a (w, k) * n k () := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
  · simp [kronCol]
  · intro b _ hb; exact Finset.sum_eq_zero fun k _ => by simp [kronCol, hb]
  · simp

/-- A double sum of entries against `R` is the trace of `R` times `f` applied to the column of the
    basis vector `ν`. -/
theorem trace_flatAct_eq {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : Matrix ι ι ℂ) (f : Matrix ι (ι × κ) ℂ) (ν : κ) :
    ∑ t, ∑ t', R t t' * f t' (t, ν) = (R * (f * kronCol ι (basisCol ν))).trace := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_kronCol_apply]
  simp [basisCol]

/-- `1 ⊗ₖ G` maps the column of `n` to the column of `G * n`. -/
theorem kron_one_mul_kronCol {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (G : Matrix κ' κ ℂ) (n : Matrix κ Unit ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ G) * kronCol ι n = kronCol ι (G * n) := by
  ext ⟨w, k⟩ w'
  rw [mul_kronCol_apply]
  simp [kronCol, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply]

/-- `G ⊗ₖ 1` times the column of `n` is the column of `n` times `G`. -/
theorem kron_mul_kronCol {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [DecidableEq κ] (G : Matrix ι' ι ℂ) (n : Matrix κ Unit ℂ) :
    (G ⊗ₖ (1 : Matrix κ κ ℂ)) * kronCol ι n = kronCol ι' n * G := by
  ext ⟨w, k⟩ w'
  rw [mul_kronCol_apply, Matrix.mul_apply]
  simp [kronCol, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

end SymPlGH.Evaluation.Odd.Chains
