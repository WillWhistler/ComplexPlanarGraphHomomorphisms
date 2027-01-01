module

public import SymPlGH.Statement.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Local bipartite holographic identity

The left side applies one matrix to every ordered signature port; the
right side applies its inverse with the opposite index orientation. The
two factors cancel when the transformed ports are contracted. The theorem
works for any finite domain and arity, including zero, and does not use
planarity. A separate network theorem will apply this identity at every
edge of a well-formed bipartite code.
-/

@[expose] public section

namespace SymPlGH.Problem.Holographic

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K] {d : ℕ}

/-- The left signature after a change of basis on every ordered port. -/
noncomputable def leftSignature
    (A : Matrix (Fin d) (Fin d) K)
    (signature : Signature K d) : Signature K d where
  arity := signature.arity
  table output :=
    ∑ input : Fin signature.arity → Fin d,
      signature.table input *
        ∏ port : Fin signature.arity,
          A (input port) (output port)

/-- The right signature uses the inverse matrix with opposite index
orientation, so an edge has the matrix product A A⁻¹. -/
noncomputable def rightSignature
    (A : Matrix (Fin d) (Fin d) K)
    (signature : Signature K d) : Signature K d where
  arity := signature.arity
  table output :=
    ∑ input : Fin signature.arity → Fin d,
      signature.table input *
        ∏ port : Fin signature.arity,
          A⁻¹ (output port) (input port)

/-- The matrix acts with opposite orientations on the two sides of the
bipartition. Palette cardinalities and arities are preserved. -/
noncomputable def palette
    (A : Matrix (Fin d) (Fin d) K)
    (original : Palette K d) : Palette K d where
  left := original.left.map (leftSignature A)
  right := original.right.map (rightSignature A)

/-- The holographic transform keeps the arity of a left signature. -/
@[simp]
theorem leftSignature_arity
    (A : Matrix (Fin d) (Fin d) K)
    (signature : Signature K d) :
    (leftSignature A signature).arity = signature.arity :=
  rfl

/-- The holographic transform keeps the arity of a right signature. -/
@[simp]
theorem rightSignature_arity
    (A : Matrix (Fin d) (Fin d) K)
    (signature : Signature K d) :
    (rightSignature A signature).arity = signature.arity :=
  rfl

/-- Each matrix/inverse-matrix pair cancels at one edge. -/
theorem edge_kernel
    (A : Matrix (Fin d) (Fin d) K)
    (hunit : IsUnit A.det)
    (input output : Fin d) :
    (∑ middle : Fin d,
      A input middle * A⁻¹ middle output) =
        if input = output then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) K =>
      M input output) (Matrix.mul_nonsing_inv A hunit)
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The same cancellation holds for every ordered bundle of wires.
For arity zero the unique empty assignment contributes one. -/
theorem parallel_kernel
    (A : Matrix (Fin d) (Fin d) K)
    (hunit : IsUnit A.det)
    {arity : ℕ}
    (input output : Fin arity → Fin d) :
    (∑ middle : Fin arity → Fin d,
      (∏ port : Fin arity,
        A (input port) (middle port)) *
      (∏ port : Fin arity,
        A⁻¹ (middle port) (output port))) =
        if input = output then 1 else 0 := by
  classical
  calc
    _ = ∑ middle : Fin arity → Fin d,
          ∏ port : Fin arity,
            A (input port) (middle port) *
              A⁻¹ (middle port) (output port) := by
      congr 1
      funext middle
      rw [Finset.prod_mul_distrib]
    _ = ∏ port : Fin arity,
          ∑ middle : Fin d,
            A (input port) middle * A⁻¹ middle (output port) := by
      rw [Fintype.prod_sum]
    _ = ∏ port : Fin arity,
          if input port = output port then (1 : K) else 0 := by
      congr 1
      funext port
      exact edge_kernel A hunit (input port) (output port)
    _ = if input = output then 1 else 0 := by
      by_cases h : input = output
      · subst output
        simp
      · have hdiff : ∃ port : Fin arity,
            input port ≠ output port := by
          by_contra hnone
          apply h
          funext port
          by_contra hport
          exact hnone ⟨port, hport⟩
        obtain ⟨port, hport⟩ := hdiff
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ port)
          (by simp [hport])

end SymPlGH.Problem.Holographic
