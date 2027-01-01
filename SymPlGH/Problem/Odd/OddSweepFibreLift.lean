module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Logic.Function.Iterate
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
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
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Lifting sweep return times through a translation fibre

After a return in the quotient, the sweep acts on the fibre by one
translation. Equivariance makes its iterates the powers of that
translation, so a p-power return time lifts to a p-power.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

variable {S Q H : Type*} [Group H] [MulAction H S]

private theorem iterate_smul_eq_pow_smul (h : H) (n : ℕ) (x : S) :
    ((h • ·)^[n]) x = h ^ n • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, mul_smul]

/-- A semiconjugacy whose fibres are transitive p-group orbits lifts
all p-power return times when the sweep commutes with that action. -/
theorem exists_power_return_of_fibre_translation
    (p : ℕ) (pGroup : IsPGroup p H)
    (step : S → S) (quotientStep : Q → Q) (project : S → Q)
    (semiconjugate : Function.Semiconj project step quotientStep)
    (fibres : ∀ x y, project x = project y → ∃ h : H, h • x = y)
    (equivariant : ∀ h : H, Function.Commute step (h • ·))
    (baseReturns : ∀ y, ∃ n : ℕ, (quotientStep^[p ^ n]) y = y) :
    ∀ x, ∃ n : ℕ, (step^[p ^ n]) x = x := by
  intro x
  obtain ⟨a, base⟩ := baseReturns (project x)
  let lifted := step^[p ^ a]
  have same : project x = project (lifted x) :=
    ((semiconjugate.iterate_right (p ^ a) x).trans base).symm
  obtain ⟨h, move⟩ := fibres x (lifted x) same
  obtain ⟨b, order⟩ := pGroup h
  refine ⟨a + b, ?_⟩
  rw [pow_add, Function.iterate_mul]
  change (lifted^[p ^ b]) x = x
  rw [((equivariant h).iterate_left (p ^ a)).iterate_eq_of_map_eq _ move.symm,
    iterate_smul_eq_pow_smul, order, one_smul]

end SymPlGH.TwoSorted
