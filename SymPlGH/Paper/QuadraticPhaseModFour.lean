module

public import SymPlGH.Paper.QuadraticPhaseSums
public import Mathlib.GroupTheory.PGroup
public import Batteries.Data.List.Count
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Quadratic sums modulo four

Let `V` be a finite abelian group with `2 v = 0` for all `v`, and `Q : V → ℤ/4` a form
with `x ↦ i^{Q(x)}` a quadratic phase on `V`. Then `|∑_x i^{Q(x)}|²` is `0` or
`|V| |R| = 2^{n + r}`, with `R` the radical, and a nonzero sum is a fourth root of
unity times a power of `1 + i` (Lemma 10.8).
-/

@[expose] public section

namespace SymPlGH.Paper.QuadraticPhase

open Complex
open scoped Classical

/-- A Gaussian integer of norm `2^m` is a fourth root of unity times `(1 + i)^m`. -/
theorem gaussian_norm_two_pow (m : ℕ) :
    ∀ a b : ℤ, a ^ 2 + b ^ 2 = 2 ^ m → ∃ u : ℂ, u ^ 4 = 1 ∧ (a + b * I : ℂ) = u * (1 + I) ^ m := by
  induction m with
  | zero =>
    intro a b h
    simp only [pow_zero] at h
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have hI4 : I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
    refine ⟨(a + b * I : ℂ), ?_, by simp⟩
    interval_cases a <;> interval_cases b <;> simp at h <;> push_cast <;> ring_nf <;> simp [hI4]
  | succ m ih =>
    intro a b h
    -- `a` and `b` have the same parity
    have heven : Even (a ^ 2 + b ^ 2) := ⟨2 ^ m, by rw [h, pow_succ]; ring⟩
    have hsq : Even ((a + b) ^ 2) := by
      have e : (a + b) ^ 2 = (a ^ 2 + b ^ 2) + 2 * (a * b) := by ring
      rw [e]; exact heven.add (even_two_mul _)
    obtain ⟨s, hs⟩ := (Int.even_pow.mp hsq).1
    set t := s - a with ht
    have hab : a = s - t ∧ b = s + t := by constructor <;> omega
    have hst : s ^ 2 + t ^ 2 = 2 ^ m := by
      rw [hab.1, hab.2] at h
      have e : (s - t) ^ 2 + (s + t) ^ 2 = 2 * (s ^ 2 + t ^ 2) := by ring
      rw [e, pow_succ' (2 : ℤ) m] at h
      linarith
    obtain ⟨u, hu, he⟩ := ih s t hst
    refine ⟨u, hu, ?_⟩
    rw [hab.1, hab.2, pow_succ]
    push_cast
    have : ((s : ℂ) - t) + ((s : ℂ) + t) * I = (s + t * I) * (1 + I) := by ring_nf; rw [I_sq]; ring
    rw [this, he]; ring

/-- The real part of `i^n`, `n ∈ ℤ/4`. -/
def reFour : ZMod 4 → ℤ := ![1, 0, -1, 0]
/-- The imaginary part of `i^n`, `n ∈ ℤ/4`. -/
def imFour : ZMod 4 → ℤ := ![0, 1, 0, -1]

theorem I_pow_val (n : ZMod 4) : I ^ n.val = (reFour n : ℂ) + (imFour n : ℂ) * I := by
  fin_cases n <;> simp [reFour, imFour, ZMod.val, pow_succ]

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem card_two_pow_of_two_nsmul {G : Type*} [AddCommGroup G] [Fintype G]
    (h : ∀ x : G, 2 • x = 0) : ∃ n, Fintype.card G = 2 ^ n := by
  have hp : IsPGroup 2 (Multiplicative G) := fun g => ⟨1, by
    rw [pow_one]; exact congrArg Multiplicative.ofAdd (h (Multiplicative.toAdd g))⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  refine ⟨n, ?_⟩
  rw [← hn, Nat.card_eq_fintype_card]
  exact Fintype.card_congr Multiplicative.ofAdd

/-- **Quadratic sums modulo four.** -/
theorem quadSum_modFour (h2 : ∀ x : V, 2 • x = 0) (Q : V → ZMod 4)
    (hz : IsQuadraticPhase ⊤ 0 (fun x => I ^ (Q x).val)) :
    (∃ n r, Fintype.card V = 2 ^ n ∧ Fintype.card hz.radical = 2 ^ r ∧
      (normSq (∑ x, I ^ (Q x).val) = 0 ∨ normSq (∑ x, I ^ (Q x).val) = 2 ^ (n + r))) ∧
    ((∑ x, I ^ (Q x).val) = 0 ∨
      ∃ (k : ℕ) (u : ℂ), u ^ 4 = 1 ∧ (∑ x, I ^ (Q x).val) = u * (1 + I) ^ k) := by
  classical
  -- the sum as a coset sum against the trivial character
  have hS : (∑ x, I ^ (Q x).val) = cosetSum ⊤ 0 (fun x => I ^ (Q x).val) 0 := by
    unfold cosetSum
    simp only [zero_add, AddChar.zero_apply, mul_one]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun x => AddSubgroup.mem_top x)).symm
      _ _ fun x => rfl)
  have hcardK : Fintype.card (⊤ : AddSubgroup V) = Fintype.card V :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => AddSubgroup.mem_top x)
  obtain ⟨n, hn⟩ := card_two_pow_of_two_nsmul h2
  obtain ⟨r, hr⟩ := card_two_pow_of_two_nsmul (G := hz.radical) fun x =>
    Subtype.ext (Subtype.ext (by simpa using h2 x.1.1))
  have hnorm := hz.normSq_cosetSum 0
  rw [← hS, hcardK, hn, hr] at hnorm
  have hnorm' : normSq (∑ x, I ^ (Q x).val) = 0 ∨ normSq (∑ x, I ^ (Q x).val) = 2 ^ (n + r) := by
    split_ifs at hnorm
    · right; rw [pow_add]; exact_mod_cast hnorm
    · left; exact_mod_cast hnorm
  refine ⟨⟨n, r, hn, hr, hnorm'⟩, ?_⟩
  -- the sum is a Gaussian integer
  set a : ℤ := ∑ x, reFour (Q x)
  set b : ℤ := ∑ x, imFour (Q x)
  have hab : (∑ x, I ^ (Q x).val) = (a + b * I : ℂ) := by
    simp only [a, b, I_pow_val, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast; rfl
  rcases hnorm' with h0 | hpow
  · left; exact normSq_eq_zero.mp h0
  · right
    rw [hab] at hpow ⊢
    have hint : a ^ 2 + b ^ 2 = 2 ^ (n + r) := by
      have : normSq (a + b * I : ℂ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
        have e : ((a : ℂ) + (b : ℂ) * I) = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * I := by push_cast; rfl
        rw [e, normSq_add_mul_I]
      rw [this] at hpow
      exact_mod_cast hpow
    obtain ⟨u, hu, he⟩ := gaussian_norm_two_pow _ a b hint
    exact ⟨n + r, u, hu, he⟩

end SymPlGH.Paper.QuadraticPhase
