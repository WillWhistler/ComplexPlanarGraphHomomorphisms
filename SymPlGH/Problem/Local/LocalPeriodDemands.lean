module

public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Demand for full-period bundles at a vertex

An allowed local degree difference is divisible by the gcd of the
degree modulus and the edge period. Dividing by this gcd and using
a fixed Bézout coefficient converts the degree constraint to a
congruence on the number of inserted bundles.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

/-- One integer representative of the required number of incident
period bundles, computed using the reduced period and modulus. -/
def periodBundleDemand (order period : ℕ) (difference : ℤ) : ℤ :=
  let d := order.gcd period
  (period / d).gcdA (order / d) * (difference / (d : ℤ))

/-- At a legal vertex, the reduced demand equation is equivalent to
the original degree equation for full-period bundle insertion. -/
theorem periodBundleDemand_dvd_iff
    (order period : ℕ) (positive : 0 < order)
    (difference bundles : ℤ) (allowed : (order.gcd period : ℤ) ∣ difference) :
    (order / order.gcd period : ℤ) ∣ bundles - periodBundleDemand order period difference ↔
      (order : ℤ) ∣ difference - (period : ℤ) * bundles := by
  let d := order.gcd period
  let s := order / d
  let n := period / d
  let a := n.gcdA s
  let b := n.gcdB s
  let c := difference / (d : ℤ)
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left period positive
  have dnz : (d : ℤ) ≠ 0 := by exact_mod_cast dpos.ne'
  have horder : (s : ℤ) * (d : ℤ) = (order : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left order period)
  have hperiod : (n : ℤ) * (d : ℤ) = (period : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right order period)
  have hdiff : c * (d : ℤ) = difference := Int.ediv_mul_cancel allowed
  have coprime : n.Coprime s := by
    have hd := Nat.gcd_pos_of_pos_right period positive
    simpa only [n, s, d, Nat.gcd_comm order period] using Nat.coprime_div_gcd_div_gcd hd
  have bezout := Nat.gcd_eq_gcd_ab n s
  have hone : n.gcd s = 1 := coprime
  change (s : ℤ) ∣ bundles - a * c ↔ (order : ℤ) ∣ difference - (period : ℤ) * bundles
  have combine : (1 : ℤ) = (n : ℤ) * a + (s : ℤ) * b := by
    simpa only [a, b, hone, Nat.cast_one] using bezout
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨b * c - (n : ℤ) * v, ?_⟩
    rw [← hdiff, ← hperiod, ← horder]
    linear_combination (d : ℤ) * c * combine - (n : ℤ) * (d : ℤ) * hv
  · rintro ⟨v, hv⟩
    have reduced : c - (n : ℤ) * bundles = (s : ℤ) * v := by
      apply mul_right_cancel₀ dnz
      rw [← hdiff, ← hperiod, ← horder] at hv
      linear_combination hv
    refine ⟨b * bundles - a * v, ?_⟩
    linear_combination bundles * combine - a * reduced

end SymPlGH.TwoSorted
