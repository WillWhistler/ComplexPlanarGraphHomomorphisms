module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TermCongr
public import Mathlib.Tactic.TypeStar

/-!
# Signed powers on parallel bundles

Reducing an integral exponent to a nonnegative residue gives the
same value on an entry whose order divides the bundle period.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

/-- A root of unity reads a signed exponent through its nonnegative residue. -/
theorem pow_residue_eq_zpow {K : Type*} [Field K] (z : K) (N : ℕ) (positive : 0 < N) (root : z ^ N = 1) (e : ℤ) :
    z ^ (e % (N : ℤ)).toNat = z ^ e := by
  have live : z ≠ 0 := fun zero => by rw [zero, zero_pow positive.ne'] at root; exact zero_ne_one root
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast positive.ne'))]
  conv_rhs => rw [← Int.emod_add_mul_ediv e (N : ℤ)]
  rw [zpow_add₀ live, zpow_mul, zpow_natCast, root, one_zpow, mul_one]

end SymPlGH.TwoSorted
