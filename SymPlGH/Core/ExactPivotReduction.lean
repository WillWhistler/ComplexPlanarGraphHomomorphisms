module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Executable pivot-row reduction and exact reconstruction

This is the algebraic kernel of the variable-size exact linear solver
needed by the effective feature-basis builder. It walks a supplied
list of pivot rows, cancels each pivot coordinate, and returns both
the remainder and its coefficient list. The reconstruction identity
is unconditional; pivot nonzero and echelon invariants are separate.

This file establishes semantic correctness of the field-operation
algorithm, not a polynomial-time bit-machine or height bound.
-/

@[expose] public section

namespace SymPlGH

variable {F I : Type} [Field F]

/-- A row carries its designated pivot coordinate. -/
abbrev PivotRow (I F : Type) := I × (I → F)

/-- The linear combination of rows with coefficients in matching
list order. Missing coefficients contribute zero. -/
def pivotWeightedRows : List (PivotRow I F) → List F → (I → F)
  | [], _ => 0
  | _, [] => 0
  | (_, row) :: rows, coefficient :: coefficients =>
      coefficient • row + pivotWeightedRows rows coefficients

/-- Cancel each designated pivot in row-list order, recording the
coefficient used for each row. The formula is executable over a
computable field and does not search for pivots. -/
def pivotReduce : List (PivotRow I F) → (I → F) → (I → F) × List F
  | [], vector => (vector, [])
  | (pivot, row) :: rows, vector =>
      let coefficient := vector pivot / row pivot
      let rest := pivotReduce rows (vector - coefficient • row)
      (rest.1, coefficient :: rest.2)

/-- Exact reconstruction from the reduction result. This identity
does not require the rows to be independent or their pivots nonzero. -/
theorem pivotReduce_reconstruct
    (rows : List (PivotRow I F)) (vector : I → F) :
    vector = (pivotReduce rows vector).1 +
      pivotWeightedRows rows (pivotReduce rows vector).2 := by
  induction rows generalizing vector with
  | nil => simp [pivotReduce, pivotWeightedRows]
  | cons row rows ih =>
      rcases row with ⟨pivot, basis⟩
      let coefficient := vector pivot / basis pivot
      let reduced := vector - coefficient • basis
      have hsub : vector = reduced + coefficient • basis := by
        simp [reduced]
      have htail := ih reduced
      simp only [pivotReduce, pivotWeightedRows]
      rw [htail] at hsub
      convert hsub using 1; abel

/-- The recorded row combination belongs to the span of the rows'
vector parts. -/
theorem pivotWeightedRows_mem_span
    (rows : List (PivotRow I F)) (coefficients : List F) :
    pivotWeightedRows rows coefficients ∈
      Submodule.span F
        ((fun row : PivotRow I F => row.2) ''
          {row : PivotRow I F | row ∈ rows}) := by
  classical
  induction rows generalizing coefficients with
  | nil => simp [pivotWeightedRows]
  | cons row rows ih =>
      cases coefficients with
      | nil => simp [pivotWeightedRows]
      | cons coefficient coefficients =>
          rcases row with ⟨pivot, basis⟩
          simp only [pivotWeightedRows]
          apply Submodule.add_mem
          · apply Submodule.smul_mem
            exact Submodule.subset_span
              ⟨(pivot, basis), by simp, rfl⟩
          · apply (Submodule.span_mono ?_) (ih coefficients)
            intro vector hvector
            obtain ⟨r, hr, rfl⟩ := hvector
            exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩

/-- A zero remainder certifies membership in the span of the
supplied rows. -/
theorem pivotReduce_zero_remainder_mem_span
    (rows : List (PivotRow I F)) (vector : I → F)
    (hzero : (pivotReduce rows vector).1 = 0) :
    vector ∈ Submodule.span F
      ((fun row : PivotRow I F => row.2) ''
        {row : PivotRow I F | row ∈ rows}) := by
  have h := pivotReduce_reconstruct rows vector
  rw [hzero, zero_add] at h
  rw [h]
  exact pivotWeightedRows_mem_span rows (pivotReduce rows vector).2

/-- Reduction leaves a coordinate unchanged if every supplied row
vanishes there. -/
theorem pivotReduce_preserves_zero_row_coordinate
    (rows : List (PivotRow I F)) (vector : I → F) (i : I)
    (hrows : ∀ row ∈ rows, row.2 i = 0) :
    (pivotReduce rows vector).1 i = vector i := by
  induction rows generalizing vector with
  | nil => rfl
  | cons row rows ih =>
      rcases row with ⟨pivot, basis⟩
      have hhead : basis i = 0 :=
        hrows (pivot, basis) (List.mem_cons_self)
      have htail : ∀ r ∈ rows, r.2 i = 0 := by
        intro r hr
        exact hrows r (List.mem_cons_of_mem _ hr)
      change (pivotReduce rows
        (vector - (vector pivot / basis pivot) • basis)).1 i = vector i
      rw [ih _ htail]
      simp [Pi.sub_apply, Pi.smul_apply, hhead]

/-- If later rows vanish at the first pivot, the final remainder
still has that pivot cancelled. -/
theorem pivotReduce_cons_pivot_zero
    (pivot : I) (basis vector : I → F)
    (rows : List (PivotRow I F))
    (hpivot : basis pivot ≠ 0)
    (hlater : ∀ row ∈ rows, row.2 pivot = 0) :
    (pivotReduce ((pivot, basis) :: rows) vector).1 pivot = 0 := by
  change (pivotReduce rows
      (vector - (vector pivot / basis pivot) • basis)).1 pivot = 0
  rw [pivotReduce_preserves_zero_row_coordinate rows _ pivot hlater]
  simp [Pi.sub_apply, Pi.smul_apply,
    div_eq_mul_inv, hpivot]

end SymPlGH
