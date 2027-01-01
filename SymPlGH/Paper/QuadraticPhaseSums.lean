module

public import SymPlGH.Paper.QuadraticPhase
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity

@[expose] public section

noncomputable section

/-!
# Sums of quadratic phases

Let `z` be a quadratic phase on the coset `a₀ + K` of a finite abelian group `A`,
with bicharacter `B` and normalized phase `φ(u) = z(a₀ + u)/z(a₀)`, and let `ψ` be
a character of `A`. The radical `R` of `z` is the subgroup of the `w ∈ K` with
`B(·, w) = 1` on `K`. Then (Lemma 10.8):
* the sum `S(ψ) = ∑_{u ∈ K} z(a₀ + u) ψ(a₀ + u)` is zero unless `φψ` is trivial on
  `R`, and otherwise `|S(ψ)|² = |K| |R|`;
* two characters with nonzero sums have sums that differ by a root of unity.
The proof translates the sum by elements of `K`: by the bicharacter identity
`S(ψ) conj S(ψ')` is `ψ(a₀) conj ψ'(a₀) |K|` times the sum of `φψ` over the `w`
with `B(·, w) ψ conj ψ' = 1` on `K`, a coset of the radical on which `φψ` is
constant.
-/

namespace SymPlGH.Paper.QuadraticPhase

open ComplexConjugate SymPlGH.Core
open scoped Classical

section MulSum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The sum of a multiplicative function over a finite group is its order if the
function is trivial and zero otherwise. -/
theorem sum_mul_hom (f : G → ℂ) (hf : ∀ x y, f (x + y) = f x * f y) [Decidable (∀ x, f x = 1)] :
    ∑ x, f x = if ∀ x, f x = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨x₀, hx₀⟩ := h
    have e : ∑ x, f x = f x₀ * ∑ x, f x := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun x => by simp [hf]).symm
    have : (1 - f x₀) * ∑ x, f x = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm hx₀
    · exact h1

end MulSum

section Characters

variable {A : Type*} [AddCommGroup A] [Fintype A]

theorem addChar_pow_card (ψ : AddChar A ℂ) (a : A) : ψ a ^ Fintype.card A = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

theorem norm_addChar (ψ : AddChar A ℂ) (a : A) : ‖ψ a‖ = 1 := by
  have h := congrArg norm (addChar_pow_card ψ a)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h

theorem conj_eq_inv_of_norm {w : ℂ} (h : ‖w‖ = 1) : conj w = w⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

theorem mul_conj_of_norm {w : ℂ} (h : ‖w‖ = 1) : w * conj w = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp

theorem isOfFinOrder_addChar (ψ : AddChar A ℂ) (a : A) : IsOfFinOrder (ψ a) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, addChar_pow_card ψ a⟩

end Characters

variable {A : Type*} [AddCommGroup A] [Fintype A] {K : AddSubgroup A} {a₀ : A} {z : A → ℂ}

open Classical in
/-- The sum of `z ψ` over the coset `a₀ + K`. -/
noncomputable def cosetSum (K : AddSubgroup A) (a₀ : A) (z : A → ℂ) (ψ : AddChar A ℂ) : ℂ :=
  ∑ u : K, z (a₀ + u) * ψ (a₀ + u)

/-- The radical of a quadratic phase: the `w ∈ K` with `B(v, w) = 1` for every
`v ∈ K`. -/
def IsQuadraticPhase.radical (hz : IsQuadraticPhase K a₀ z) : AddSubgroup K where
  carrier := {w | ∀ v : K, bichar z a₀ v w = 1}
  zero_mem' := by
    intro v
    simp only [ZeroMemClass.coe_zero, bichar, secondDiff, add_zero]
    have h := ne_zero_of_norm hz.norm_one v.2
    have h0 := ne_zero_base hz.norm_one
    field_simp
  add_mem' := by
    intro w w' hw hw' v
    rw [AddSubgroup.coe_add, hz.bichar_add_right v.2 w.2 w'.2, hw v, hw' v, one_mul]
  neg_mem' := by
    intro w hw v
    have e := hz.bichar_add_right v.2 w.2 (K.neg_mem w.2)
    rw [add_neg_cancel, hw v, one_mul] at e
    have e0 : bichar z a₀ v 0 = 1 := by
      simp only [bichar, secondDiff, add_zero]
      have h := ne_zero_of_norm hz.norm_one v.2
      have h0 := ne_zero_base hz.norm_one
      field_simp
    rw [AddSubgroup.coe_neg, ← e, e0]

omit [Fintype A] in
theorem IsQuadraticPhase.mem_radical (hz : IsQuadraticPhase K a₀ z) (w : K) :
    w ∈ hz.radical ↔ ∀ v : K, bichar z a₀ v w = 1 := Iff.rfl

omit [Fintype A] in
/-- The normalized phase multiplies along `K` up to the bicharacter. -/
theorem IsQuadraticPhase.normalized_add (hz : IsQuadraticPhase K a₀ z) (x y : K) :
    normalized K a₀ z (x + y) = normalized K a₀ z x * normalized K a₀ z y * bichar z a₀ x y := by
  have h0 := ne_zero_base hz.norm_one
  have hx := ne_zero_of_norm hz.norm_one x.2
  have hy := ne_zero_of_norm hz.norm_one y.2
  simp only [normalized, bichar, secondDiff, AddSubgroup.coe_add, ← add_assoc]
  field_simp

/-- The product of two coset sums: `S(ψ) conj S(ψ')` is `ψ(a₀) conj ψ'(a₀) |K|` times
the sum of `φψ` over the `w ∈ K` with `B(v, w) ψ(v) conj ψ'(v) = 1` for all `v ∈ K`. -/
theorem IsQuadraticPhase.cosetSum_mul_conj (hz : IsQuadraticPhase K a₀ z) (ψ ψ' : AddChar A ℂ) :
    cosetSum K a₀ z ψ * conj (cosetSum K a₀ z ψ') =
      ψ a₀ * conj (ψ' a₀) * Fintype.card K *
        ∑ w : K, if (∀ v : K, bichar z a₀ v w * ψ v * conj (ψ' v) = 1) then
          normalized K a₀ z w * ψ w else 0 := by
  classical
  have hn := hz.norm_one
  have h0 := ne_zero_base hn
  unfold cosetSum
  rw [map_sum, Finset.sum_mul_sum]
  -- reindex the first variable as `u' + w`
  rw [Finset.sum_comm]
  have step1 : ∀ u' : K, ∑ u : K, z (a₀ + u) * ψ (a₀ + u) * conj (z (a₀ + u') * ψ' (a₀ + u')) =
      ∑ w : K, normalized K a₀ z w * ψ w *
        (bichar z a₀ u' w * (ψ (a₀ + u') * conj (ψ' (a₀ + u')))) := by
    intro u'
    refine (Fintype.sum_equiv (Equiv.addLeft u') _ _ fun w => ?_).symm
    have hzu := ne_zero_of_norm hn u'.2
    have hzw := ne_zero_of_norm hn w.2
    simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, normalized, bichar, secondDiff, map_mul,
      conj_eq_inv_of_norm (hn _ u'.2)]
    rw [show a₀ + (↑u' + ↑w) = a₀ + ↑u' + ↑w by abel, AddChar.map_add_eq_mul ψ (a₀ + u') w]
    field_simp
  rw [Finset.sum_congr rfl fun u' _ => step1 u', Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum]
  -- the inner sum is a character sum on `K`
  let χ : K → ℂ := fun v => bichar z a₀ v w * ψ v * conj (ψ' v)
  have hχ : ∀ x y : K, χ (x + y) = χ x * χ y := by
    intro x y
    simp only [χ, AddSubgroup.coe_add, hz.bicharLeft _ x.2 _ y.2 _ w.2, AddChar.map_add_eq_mul,
      map_mul]
    ring
  have hinner : ∑ u' : K, bichar z a₀ u' w * (ψ (a₀ + u') * conj (ψ' (a₀ + u'))) =
      ψ a₀ * conj (ψ' a₀) * ∑ v : K, χ v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [χ, AddChar.map_add_eq_mul, map_mul]
    ring
  rw [hinner, sum_mul_hom χ hχ]
  split_ifs with h
  · ring
  · ring

/-- **Sums of a quadratic phase, the value.** `S(ψ) conj S(ψ)` is `|K|` times the
sum of `φψ` over the radical. -/
theorem IsQuadraticPhase.cosetSum_mul_conj_self (hz : IsQuadraticPhase K a₀ z)
    (ψ : AddChar A ℂ) :
    cosetSum K a₀ z ψ * conj (cosetSum K a₀ z ψ) =
      Fintype.card K * ∑ w : hz.radical, normalized K a₀ z w * ψ (w : K) := by
  classical
  rw [hz.cosetSum_mul_conj ψ ψ, mul_conj_of_norm (norm_addChar ψ a₀), one_mul]
  congr 1
  have hcond : ∀ w : K, (∀ v : K, bichar z a₀ v w * ψ v * conj (ψ v) = 1) ↔ w ∈ hz.radical := by
    intro w
    simp only [mul_assoc, mul_conj_of_norm (norm_addChar ψ _), mul_one]
    rfl
  rw [Finset.sum_congr rfl fun w _ => if_congr (hcond w) rfl rfl, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun w => by simp) _)

omit [Fintype A] in
/-- On the radical, `φψ` is multiplicative. -/
theorem IsQuadraticPhase.radical_mul (hz : IsQuadraticPhase K a₀ z) (ψ : AddChar A ℂ)
    (x y : hz.radical) :
    normalized K a₀ z ((x + y : hz.radical) : K) * ψ (((x + y : hz.radical) : K) : A) =
      normalized K a₀ z x * ψ (x : K) * (normalized K a₀ z y * ψ (y : K)) := by
  have hb : bichar z a₀ (x : K) (y : K) = 1 := (hz.mem_radical y).mp y.2 x
  rw [AddSubgroup.coe_add, hz.normalized_add, hb, AddSubgroup.coe_add, AddChar.map_add_eq_mul]
  ring

/-- **Sums of a quadratic phase** (Lemma 10.8): the sum of `z ψ` over the
coset is zero unless `φψ` is trivial on the radical, and then `|S|² = |K| |R|`. -/
theorem IsQuadraticPhase.normSq_cosetSum (hz : IsQuadraticPhase K a₀ z) (ψ : AddChar A ℂ) :
    ((Complex.normSq (cosetSum K a₀ z ψ) : ℝ) : ℂ) =
      if ∀ w : hz.radical, normalized K a₀ z w * ψ (w : K) = 1 then
        (Fintype.card K * Fintype.card hz.radical : ℂ) else 0 := by
  classical
  rw [← Complex.mul_conj, hz.cosetSum_mul_conj_self,
    sum_mul_hom (fun w : hz.radical => normalized K a₀ z w * ψ (w : K)) (hz.radical_mul ψ)]
  split_ifs <;> ring

theorem IsQuadraticPhase.cosetSum_eq_zero (hz : IsQuadraticPhase K a₀ z) (ψ : AddChar A ℂ)
    (h : ¬ ∀ w : hz.radical, normalized K a₀ z w * ψ (w : K) = 1) : cosetSum K a₀ z ψ = 0 := by
  have e := hz.normSq_cosetSum ψ
  simp only [h, ↓reduceIte] at e
  exact Complex.normSq_eq_zero.mp (by exact_mod_cast e)

theorem IsQuadraticPhase.normSq_cosetSum_of_ne_zero (hz : IsQuadraticPhase K a₀ z)
    (ψ : AddChar A ℂ) (hS : cosetSum K a₀ z ψ ≠ 0) :
    (∀ w : hz.radical, normalized K a₀ z w * ψ (w : K) = 1) ∧
      Complex.normSq (cosetSum K a₀ z ψ) = Fintype.card K * Fintype.card hz.radical := by
  have htriv : ∀ w : hz.radical, normalized K a₀ z w * ψ (w : K) = 1 := by
    by_contra h
    exact hS (hz.cosetSum_eq_zero ψ h)
  refine ⟨htriv, ?_⟩
  have e := hz.normSq_cosetSum ψ
  simp only [htriv, implies_true, ↓reduceIte] at e
  exact_mod_cast e

/-- **Nonzero sums differ by roots of unity** (Lemma 10.8). -/
theorem IsQuadraticPhase.isOfFinOrder_cosetSum_div (hz : IsQuadraticPhase K a₀ z)
    (ψ ψ' : AddChar A ℂ) (hS : cosetSum K a₀ z ψ ≠ 0) (hS' : cosetSum K a₀ z ψ' ≠ 0) :
    IsOfFinOrder (cosetSum K a₀ z ψ / cosetSum K a₀ z ψ') := by
  classical
  have hn := hz.norm_one
  obtain ⟨htriv, hnorm⟩ := hz.normSq_cosetSum_of_ne_zero ψ hS
  obtain ⟨-, hnorm'⟩ := hz.normSq_cosetSum_of_ne_zero ψ' hS'
  set W : K → Prop := fun w => ∀ v : K, bichar z a₀ v w * ψ v * conj (ψ' v) = 1
  have hprod := hz.cosetSum_mul_conj ψ ψ'
  -- the product is nonzero, so some `w₀` satisfies the condition
  have hne : cosetSum K a₀ z ψ * conj (cosetSum K a₀ z ψ') ≠ 0 :=
    mul_ne_zero hS ((map_ne_zero _).mpr hS')
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, W w₀ := by
    by_contra hnone
    push Not at hnone
    apply hne
    rw [hprod]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ => ?_)
    have hw : ¬ W w := by simpa [W] using hnone w
    split_ifs with hc
    · exact absurd hc hw
    · rfl
  -- on the solutions, `φψ` is constant
  have hconst : ∀ w, W w → normalized K a₀ z w * ψ (w : A) = normalized K a₀ z w₀ * ψ (w₀ : A) := by
    intro w hw
    have hrad : w - w₀ ∈ hz.radical := by
      intro v
      have e1 := hw v
      have e2 := hw₀ v
      have hb : bichar z a₀ v w = bichar z a₀ v (w - w₀ : K) * bichar z a₀ v w₀ := by
        rw [← hz.bichar_add_right v.2 (w - w₀ : K).2 w₀.2, AddSubgroup.coe_sub, sub_add_cancel]
      have hψ : ψ v * conj (ψ' v) ≠ 0 := mul_ne_zero
        (by intro e; have := norm_addChar ψ v; rw [e, norm_zero] at this; exact zero_ne_one this)
        ((map_ne_zero _).mpr (by
          intro e; have := norm_addChar ψ' v; rw [e, norm_zero] at this; exact zero_ne_one this))
      have hb0 := bichar_ne_zero hn v.2 w₀.2
      rw [hb, mul_assoc, mul_assoc] at e1
      rw [mul_assoc] at e2
      have : bichar z a₀ v (w - w₀ : K) * (bichar z a₀ v w₀ * (ψ v * conj (ψ' v))) =
          1 * (bichar z a₀ v w₀ * (ψ v * conj (ψ' v))) := by rw [e1, e2, one_mul]
      exact mul_right_cancel₀ (mul_ne_zero hb0 hψ) this
    have e := htriv ⟨w - w₀, hrad⟩
    have hsplit : w = (w - w₀) + w₀ := by abel
    have hb1 : bichar z a₀ ((w - w₀ : K) : A) w₀ = 1 := by
      rw [bichar_comm]; exact (hz.mem_radical _).mp hrad w₀
    calc normalized K a₀ z w * ψ (w : A)
        = normalized K a₀ z ((w - w₀) + w₀) * ψ (((w - w₀) + w₀ : K) : A) := by rw [← hsplit]
      _ = (normalized K a₀ z (w - w₀) * ψ ((w - w₀ : K) : A)) *
            (normalized K a₀ z w₀ * ψ (w₀ : A)) := by
          rw [hz.normalized_add, hb1, AddSubgroup.coe_add, AddChar.map_add_eq_mul]; ring
      _ = _ := by rw [e, one_mul]
  -- the product is `ψ(a₀) conj ψ'(a₀) |K| |W| φψ(w₀)`
  set c := ψ a₀ * conj (ψ' a₀) * (normalized K a₀ z w₀ * ψ (w₀ : A)) with hcdef
  have hsum : (∑ w : K, if W w then normalized K a₀ z w * ψ w else 0) =
      (Finset.univ.filter W).card * (normalized K a₀ z w₀ * ψ (w₀ : A)) := by
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun w hw =>
      hconst w (Finset.mem_filter.mp hw).2, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hprod
  -- divide by `|S(ψ')|²`
  set t : ℂ := (Fintype.card K * (Finset.univ.filter W).card : ℂ) /
    (Complex.normSq (cosetSum K a₀ z ψ') : ℂ) with htdef
  have hratio : cosetSum K a₀ z ψ / cosetSum K a₀ z ψ' = c * t := by
    rw [← mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).mpr hS'), hprod, Complex.mul_conj,
      htdef, hcdef]
    ring
  -- the real factor is one, since both sums have the same absolute value
  have hcn : ‖c‖ = 1 := by
    rw [hcdef, norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_addChar, norm_addChar,
      norm_addChar, normalized, norm_div, hn _ (w₀ : K).2]
    have e := hn 0 K.zero_mem
    rw [add_zero] at e
    rw [e]; norm_num
  have hmod : ‖cosetSum K a₀ z ψ / cosetSum K a₀ z ψ'‖ = 1 := by
    rw [norm_div]
    have h1 : ‖cosetSum K a₀ z ψ‖ ^ 2 = ‖cosetSum K a₀ z ψ'‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hnorm, hnorm']
    have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
    rw [this, div_self (norm_ne_zero_iff.mpr hS')]
  have ht : ∃ r : ℝ, 0 ≤ r ∧ t = r := ⟨(Fintype.card K * (Finset.univ.filter W).card : ℝ) /
      Complex.normSq (cosetSum K a₀ z ψ'),
    div_nonneg (by positivity) (Complex.normSq_nonneg _), by simp [t]⟩
  obtain ⟨r, hr0, hrt⟩ := ht
  have hr1 : r = 1 := by
    rw [hratio, norm_mul, hcn, one_mul, hrt, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0] at hmod
    exact hmod
  rw [hratio, hrt, hr1, Complex.ofReal_one, mul_one, hcdef]
  -- a product of roots of unity
  have hφ : IsOfFinOrder (normalized K a₀ z w₀) := by
    have hq := ((isQuadraticPhase_tfae hn).out 1 4).mp hz
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by positivity, hq.pow_two_card w₀⟩
  have hc' : IsOfFinOrder (conj (ψ' a₀)) := by
    have hinv : conj (ψ' a₀) = ψ' (-a₀) := by
      rw [conj_eq_inv_of_norm (norm_addChar ψ' a₀)]
      exact (eq_inv_of_mul_eq_one_left (by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])).symm
    rw [hinv]
    exact isOfFinOrder_addChar ψ' (-a₀)
  exact ((isOfFinOrder_addChar ψ a₀).mul hc').mul (hφ.mul (isOfFinOrder_addChar ψ _))

end SymPlGH.Paper.QuadraticPhase
