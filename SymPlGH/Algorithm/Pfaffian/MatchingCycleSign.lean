module

public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationSign
public import Mathlib.GroupTheory.Perm.Fin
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
# Pfaffian sign of a cyclic change of matching pairs

If the vertices are enumerated around one alternating cycle, the
first matching pairs consecutive vertices `(0,1), (2,3), ...` and the
second pairs `(1,2), (3,4), ..., (2m-1,0)`. The latter representation
is the one-step rotation of the former. Its permutation sign changes
by `-1`; all other sign changes are the direction signs of the edges.
This is the algebraic half of the cyclewise Kasteleyn sign argument.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- Rotating a positive even number of vertices once is odd. -/
theorem sign_finRotate_even (m : ℕ) (hm : 0 < m) :
    Equiv.Perm.sign (finRotate (2 * m)) = -1 := by
  rw [sign_finRotate]
  have hcount : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  rw [hcount, pow_add, pow_one, pow_mul]
  simp

/-- A cyclic shift sends the first vertex of a pair to its second. -/
theorem finRotate_blockFirst {m : ℕ} (i : Fin m) :
    finRotate (2 * m) (blockFirst i) = blockSecond i := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  haveI : NeZero (2 * m) := ⟨by omega⟩
  rw [finRotate_apply]
  apply Fin.ext
  simp only [Fin.add_def, blockFirst, blockSecond, Fin.val_mk,
    Fin.val_one' (2 * m)]
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
  rw [Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 < 2 * m)]

/-- The shifted second vertex is the first vertex of the next pair,
with the final pair wrapping back to zero. -/
theorem finRotate_blockSecond {m : ℕ} (i : Fin m) :
    finRotate (2 * m) (blockSecond i) =
      blockFirst (finRotate m i) := by
  by_cases hm1 : m = 1
  · subst m
    fin_cases i
    decide
  have hmpos : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hm : 2 ≤ m := by omega
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2 * m) := ⟨by omega⟩
  rw [finRotate_apply, finRotate_apply]
  apply Fin.ext
  simp only [Fin.add_def, blockFirst, blockSecond, Fin.val_mk,
    Fin.val_one' m, Fin.val_one' (2 * m)]
  rw [Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
  by_cases hlast : i.val + 1 = m
  · have hleft : (2 * i.val + 1 + 1) % (2 * m) = 0 := by
      rw [show 2 * i.val + 1 + 1 = 2 * m by omega]
      exact Nat.mod_self _
    have hright : (i.val + 1) % m = 0 := by
      rw [hlast]
      exact Nat.mod_self _
    simp [hleft, hright]
  · have hlt : i.val + 1 < m := by omega
    rw [Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 + 1 < 2 * m),
      Nat.mod_eq_of_lt hlt]
    omega

end
end SymPlGH.Algorithm.Pfaffian
