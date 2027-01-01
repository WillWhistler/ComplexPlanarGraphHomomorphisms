module

public import Mathlib.GroupTheory.Perm.ConjAct
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Proof-side orbit counts for finite permutations

The executable source checker counts orbits by bounded iteration on numeric
tables.  Surgery arguments are clearer at the permutation level, where
nontrivial cycles and fixed points can be manipulated independently.  This
module defines that proof-side orbit count and proves its basic relabelling
and inversion invariances.

This is neutral SymPlGH-owned finite-permutation infrastructure with no
dependency on a colouring theorem. The exact bridge to
`MapCode.countOrbits` is kept in `SymPlGH.Source.OrbitCountBridge`.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Total number of permutation orbits: nontrivial cycles plus fixed
points. -/
def orbitCount (permutation : Equiv.Perm α) : ℕ :=
  permutation.cycleType.card +
    Fintype.card {point // permutation point = point}

/-- The proof-side orbit count can equivalently be read from the finite set
of nontrivial cycle factors and the fixed-point subtype. -/
theorem orbitCount_eq_card_cycleFactorsFinset_add
    (permutation : Equiv.Perm α) :
    orbitCount permutation =
      permutation.cycleFactorsFinset.card +
        Fintype.card {point // permutation point = point} := by
  unfold orbitCount
  rw [Equiv.Perm.cycleType_def, Multiset.card_map]
  rfl

/-- Relabelling a finite permutation by conjugation preserves its number of
orbits. -/
theorem orbitCount_conj
    (permutation relabelling : Equiv.Perm α) :
    orbitCount (relabelling * permutation * relabelling⁻¹) =
      orbitCount permutation := by
  unfold orbitCount
  rw [Equiv.Perm.cycleType_conj]
  congr 1
  refine Fintype.card_congr
    (Equiv.subtypeEquiv relabelling.symm fun point => ?_)
  constructor
  · intro hfixed
    have h := congrArg relabelling.symm hfixed
    simpa [Equiv.Perm.mul_apply] using h
  · intro hfixed
    have h := congrArg relabelling hfixed
    simpa [Equiv.Perm.mul_apply] using h

/-- Reversing every cycle preserves the number of permutation orbits. -/
theorem orbitCount_inv (permutation : Equiv.Perm α) :
    orbitCount permutation⁻¹ = orbitCount permutation := by
  unfold orbitCount
  rw [Equiv.Perm.cycleType_inv]
  congr 1
  refine Fintype.card_congr
    ((Equiv.refl α).subtypeEquiv fun point => ?_)
  simp only [Equiv.refl_apply]
  constructor
  · intro hfixed
    conv_lhs => rw [← hfixed]
    simp
  · intro hfixed
    conv_lhs => rw [← hfixed]
    simp

/-- The identity has one orbit for each point. -/
theorem orbitCount_one :
    orbitCount (1 : Equiv.Perm α) = Fintype.card α := by
  unfold orbitCount
  simp [Equiv.Perm.cycleType_one]

end SymPlGH.Source.Permutation
