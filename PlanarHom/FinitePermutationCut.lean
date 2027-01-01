/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FinitePermutationCut.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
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
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-! finite-permutation cut lemma. A unique exit from a cut must lie in every
cycle that enters the cut from outside. No parity or topology oracle is used. -/

@[expose] public section

namespace PlanarHom.FinitePermutationCut

 theorem iterate_crosses_cut {A : Type*} (f : A → A) (q : A → Prop) (x : A) (n : ℕ)
    (hin : q x) (hout : ¬q (f^[n] x)) :
    ∃ k, k<n ∧ q (f^[k] x) ∧ ¬q (f (f^[k] x)) := by
  classical
  induction n with
  | zero => exact False.elim (hout hin)
  | succ n ih =>
      by_cases hn : q (f^[n] x)
      · exact ⟨n,Nat.lt_succ_self _,hn,by simpa only [Function.iterate_succ_apply'] using hout⟩
      · obtain ⟨k,hk,h₁,h₂⟩ := ih hn
        exact ⟨k,Nat.lt_trans hk (Nat.lt_succ_self _),h₁,h₂⟩

 theorem sameCycle_of_unique_exit {A : Type*} [Finite A] (P : Equiv.Perm A) (q : A → Prop)
    (a b : A) (hin : q (P a)) (hout : ¬q a)
    (hunique : ∀ x, q x → ¬q (P x) → x=b) : P.SameCycle a b := by
  have hc : P.SameCycle (P a) a := Equiv.Perm.sameCycle_apply_left.mpr .rfl
  obtain ⟨n,hn⟩ := hc.exists_nat_pow_eq
  have hexit : ¬q (P^[n] (P a)) := by simpa only [Equiv.Perm.iterate_eq_pow,hn] using hout
  obtain ⟨k,_,hk₁,hk₂⟩ := iterate_crosses_cut P q (P a) n hin hexit
  have he := hunique _ hk₁ hk₂
  have hi : P^[k+1] a=b := by rw [Function.iterate_succ_apply]; exact he
  exact ⟨(k+1:ℕ),by simpa only [zpow_natCast,Equiv.Perm.iterate_eq_pow] using hi⟩

end PlanarHom.FinitePermutationCut
