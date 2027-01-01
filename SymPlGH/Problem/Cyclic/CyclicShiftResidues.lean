module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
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
public import Mathlib.Algebra.Group.TypeTags.Finite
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
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.TypeStar

/-!
# Divisors describing subgroups of degree residues
-/

@[expose] public section

namespace SymPlGH.TwoSorted

/-- Pulling an additive subgroup of the degree residues back along the
integer cast gives precisely the integer multiples of a positive
divisor of the degree modulus. -/
theorem exists_residueSubgroup_divisor
    {order : ℕ} (positive : 0 < order) (S : AddSubgroup (ZMod order)) :
    ∃ divisor : ℕ, 0 < divisor ∧ divisor ∣ order ∧
      ∀ m : ℤ, (m : ZMod order) ∈ S ↔ (divisor : ℤ) ∣ m := by
  let T := S.comap (Int.castAddHom (ZMod order))
  obtain ⟨w, gen⟩ := IsAddCyclic.exists_generator (α := T)
  have equal : AddSubgroup.zmultiples w.val = T := by
    ext a
    change (∃ m : ℤ, m • w.val = a) ↔ a ∈ T
    constructor
    · rintro ⟨m,rfl⟩
      exact T.zsmul_mem w.property m
    · intro member
      obtain ⟨m,read⟩ := gen ⟨a,member⟩
      exact ⟨m,congrArg Subtype.val read⟩
  have mem (m : ℤ) : (m : ZMod order) ∈ S ↔ (w.val.natAbs : ℤ) ∣ m := by
    change m ∈ T ↔ _
    have same := (Int.zmultiples_natAbs w.val).trans equal
    exact (Iff.of_eq (congrArg (fun H : AddSubgroup ℤ => m ∈ H) same.symm)).trans
      Int.mem_zmultiples_iff
  have divides : w.val.natAbs ∣ order := by
    rw [← Int.natCast_dvd_natCast,← mem]
    simpa only [Int.cast_natCast,ZMod.natCast_self] using S.zero_mem
  have nonzero : w.val.natAbs ≠ 0 := by
    intro zero
    rw [zero,zero_dvd_iff] at divides
    exact (Nat.ne_of_gt positive) divides
  exact ⟨w.val.natAbs,Nat.pos_of_ne_zero nonzero,divides,mem⟩

end SymPlGH.TwoSorted
