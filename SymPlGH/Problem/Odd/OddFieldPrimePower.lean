module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Field.Basic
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
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# A nonconstant odd-prime power of a degree field

Divide by one occupied entry after taking a legal power. The least
common multiple of the odd ratio orders detects a prime at which
the normalized powered field is still nonconstant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {I K : Type*} [Fintype I] [Field K]

/-- The normalization is the reciprocal of the powered reference
entry. Its exponent is divisible by the full two-primary period. -/
theorem exists_oddPrime_normalizedPower_of_phaseVariation
    (f : I → K) (a₀ : I) (anchor : f a₀ ≠ 0) (t oddPeriod : ℕ) (odd : Odd oddPeriod)
    (roots : ∀ i, f i = 0 ∨ f i ^ (oddPeriod * 2 ^ t) = 1)
    (variation : ∃ i j, f i ≠ 0 ∧ f j ≠ 0 ∧ f i ^ (2 ^ t : ℕ) ≠ f j ^ (2 ^ t : ℕ)) :
    ∃ exponent p : ℕ, 0 < exponent ∧ (2 ^ t : ℕ) ∣ exponent ∧ p.Prime ∧ Odd p ∧
      ∃ scale : Kˣ, (scale : K) = (f a₀ ^ exponent)⁻¹ ∧
        (∀ i, f i ≠ 0 → ((scale : K) * f i ^ exponent) ^ p = 1) ∧
        ∃ i j, f i ≠ 0 ∧ f j ≠ 0 ∧ f i ^ exponent ≠ f j ^ exponent := by
  let Live := {i // f i ≠ 0}
  let x (i : Live) := (f i.val / f a₀) ^ (2 ^ t : ℕ)
  have xRoot (i : Live) : x i ^ oddPeriod = 1 := by
    dsimp only [x]
    rw [← pow_mul,mul_comm,div_pow,(roots i.val).resolve_left i.property,
      (roots a₀).resolve_left anchor,div_one]
  let d := (Finset.univ : Finset Live).lcm (fun i => orderOf (x i))
  have dPeriod : d ∣ oddPeriod :=
    Finset.lcm_dvd (fun i _ => orderOf_dvd_of_pow_eq_one (xRoot i))
  have dPos : 0 < d := Nat.pos_of_dvd_of_pos dPeriod odd.pos
  have orderDivides (i : Live) : orderOf (x i) ∣ d := Finset.dvd_lcm (Finset.mem_univ _)
  have dNontrivial : d ≠ 1 := by
    intro trivial
    have one (i : Live) : x i = 1 :=
      orderOf_eq_one_iff.mp (Nat.dvd_one.mp (trivial ▸ orderDivides i))
    have constant (i : Live) : f i.val ^ (2 ^ t : ℕ) = f a₀ ^ (2 ^ t : ℕ) := by
      have hi := one i
      change (f i.val / f a₀) ^ (2 ^ t : ℕ) = 1 at hi
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ anchor)] at hi
      exact hi
    obtain ⟨i,j,hi,hj,different⟩ := variation
    exact different ((constant ⟨i,hi⟩).trans (constant ⟨j,hj⟩).symm)
  obtain ⟨p,prime,divides⟩ := Nat.exists_prime_and_dvd dNontrivial
  let z := d / p
  have zPos : 0 < z := Nat.div_pos (Nat.le_of_dvd dPos divides) prime.pos
  have power (i : Live) : (x i ^ z) ^ p = 1 := by
    rw [← pow_mul,show z * p = d from Nat.div_mul_cancel divides]
    exact orderOf_dvd_iff_pow_eq_one.mp (orderDivides i)
  have someNonone : ∃ i : Live, x i ^ z ≠ 1 := by
    by_contra! equal
    have lower : d ∣ z := Finset.lcm_dvd (fun i _ => orderOf_dvd_of_pow_eq_one (equal i))
    exact (Nat.not_le_of_gt (Nat.div_lt_self dPos prime.one_lt)) (Nat.le_of_dvd zPos lower)
  let exponent := (2 ^ t : ℕ) * z
  have expPos : 0 < exponent := Nat.mul_pos (pow_pos (by decide) _) zPos
  let scale := (Units.mk0 (f a₀ ^ exponent) (pow_ne_zero _ anchor))⁻¹
  have read (i : Live) : (scale : K) * f i.val ^ exponent = x i ^ z := by
    dsimp only [x,scale,exponent]
    rw [← pow_mul,div_pow,div_eq_mul_inv]
    simp only [Units.val_inv_eq_inv_val,Units.val_mk0,mul_comm]
  refine ⟨exponent,p,expPos,dvd_mul_right _ _,prime,odd.of_dvd_nat (divides.trans dPeriod),
    scale,rfl,fun i hi => ?_,?_⟩
  · rw [read ⟨i,hi⟩]
    exact power ⟨i,hi⟩
  · obtain ⟨i,nonone⟩ := someNonone
    refine ⟨i.val,a₀,i.property,anchor,fun eq => nonone ?_⟩
    rw [← read i,eq]
    exact inv_mul_cancel₀ (pow_ne_zero _ anchor)

end SymPlGH.TwoSorted
