module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Tactic.Group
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
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Order.Hom.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Separation of a positive conjugate spectral pair

The concrete three eigenvalues in Xia–Zhang–Zhao (2007), Lemma 8,
are one rational value and a positive quadratic conjugate pair. The
paper observes that the square of the rational value differs from the
product of the conjugates. The argument below states the other
essential ingredient explicitly: any multiplicative relation is
preserved when the two conjugates are swapped.
-/

@[expose] public section

namespace SymPlGH.XZZ

variable {K : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- A swapped positive conjugate pair has no nontrivial homogeneous
integer relation when its product differs from the square of the
fixed eigenvalue. The swap premise is the exact algebraic-conjugation
property to verify for the concrete quadratic roots. -/
theorem no_homogeneous_relation_of_conjugate_pair
    (alpha beta gamma : K)
    (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hgamma : 0 < gamma)
    (hbetaGamma : beta ≠ gamma)
    (hproduct : alpha ^ 2 ≠ beta * gamma)
    (hswap : ∀ l m k : ℤ,
      alpha ^ l * beta ^ m * gamma ^ k = 1 →
      alpha ^ l * beta ^ k * gamma ^ m = 1) :
    ∀ l m k : ℤ,
      l + m + k = 0 →
      alpha ^ l * beta ^ m * gamma ^ k = 1 →
      l = 0 ∧ m = 0 ∧ k = 0 := by
  intro l m k hsum hrelation
  have hswapped := hswap l m k hrelation
  have hpair : beta ^ m * gamma ^ k =
      beta ^ k * gamma ^ m := by
    have hleft : alpha ^ l * (beta ^ m * gamma ^ k) = 1 := by
      simpa only [mul_assoc] using hrelation
    have hright : alpha ^ l * (beta ^ k * gamma ^ m) = 1 := by
      simpa only [mul_assoc] using hswapped
    exact (mul_left_cancel₀ (zpow_ne_zero _ (ne_of_gt halpha)))
      (hleft.trans hright.symm)
  have hratio : (beta / gamma) ^ (m - k) = 1 := by
    calc
      (beta / gamma) ^ (m - k) =
          beta ^ (m - k) / gamma ^ (m - k) :=
            div_zpow beta gamma _
      _ = (beta ^ m * gamma ^ k) /
            (beta ^ k * gamma ^ m) := by
              rw [zpow_sub₀ (ne_of_gt hbeta),
                zpow_sub₀ (ne_of_gt hgamma)]
              simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
              ring
      _ = 1 := by
        rw [hpair]
        exact div_self
          (mul_ne_zero (zpow_ne_zero _ (ne_of_gt hbeta))
            (zpow_ne_zero _ (ne_of_gt hgamma)))
  have hmk : m = k := by
    have hdiv : beta / gamma ≠ 1 := by
      intro heq
      exact hbetaGamma
        ((div_eq_one_iff_eq (ne_of_gt hgamma)).mp heq)
    have hdiff : m - k = 0 :=
      (zpow_eq_one_iff_right₀
        (le_of_lt (div_pos hbeta hgamma)) hdiv).mp hratio
    omega
  have hl : l = -(2 * m) := by omega
  have hproductPower :
      ((beta * gamma) / alpha ^ 2) ^ m = 1 := by
    have hpow : (alpha ^ 2) ^ m = alpha ^ ((2 : ℤ) * m) := by
      simpa only [zpow_ofNat] using
        (zpow_mul alpha (2 : ℤ) m).symm
    calc
      ((beta * gamma) / alpha ^ 2) ^ m =
          alpha ^ l * beta ^ m * gamma ^ k := by
            rw [hl, ← hmk]
            rw [div_zpow, mul_zpow, hpow, zpow_neg]
            simp only [div_eq_mul_inv, mul_comm, mul_left_comm,
              mul_assoc]
      _ = 1 := hrelation
  have hmzero : m = 0 := by
    have hdiv : (beta * gamma) / alpha ^ 2 ≠ 1 := by
      intro heq
      exact hproduct
        (Eq.symm ((div_eq_one_iff_eq
          (pow_ne_zero _ (ne_of_gt halpha))).mp heq))
    exact (zpow_eq_one_iff_right₀
      (le_of_lt (div_pos (mul_pos hbeta hgamma)
        (pow_pos halpha _))) hdiv).mp hproductPower
  constructor
  · omega
  constructor
  · exact hmzero
  · omega

end SymPlGH.XZZ
