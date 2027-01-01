module

public import SymPlGH.Problem.Odd.OddSpectrumFourierFactor

/-!
# Energy of the mixed chart coefficients

On a chart with a bent Fourier sum, the translates of its phase
vector are orthogonal. In the mixed measure this already suffices
for the full energy identity by summing over one chart at a time.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A I H D : Type*} [Fintype I] [AddCommGroup H] [Fintype H]

private theorem sum_conj_shift_mul_of_bent (e : AddChar H ℂ → ℂ)
    (bent : ∀ h, (∑ χ, e χ * χ h) * conj (∑ χ, e χ * χ h) = (Fintype.card H : ℂ))
    (δ : AddChar H ℂ) :
    (∑ χ, conj (e χ) * e (χ + δ)) = if δ = 0 then (Fintype.card H : ℂ) else 0 := by
  have count : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have expand :
      (∑ h, conj (δ h) * ((∑ χ, e χ * χ h) * conj (∑ χ, e χ * χ h))) =
        (Fintype.card H : ℂ) * ∑ χ, conj (e χ) * e (χ + δ) := by
    calc
      _ = ∑ h : H, ∑ χ : AddChar H ℂ, ∑ ψ : AddChar H ℂ,
          (conj (e χ) * e ψ) * (conj ((χ + δ) h) * ψ h) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [mul_comm (∑ χ, e χ * χ h) (conj (∑ χ, e χ * χ h)), ← mul_assoc]
        simp only [map_sum, map_mul]
        rw [show conj (δ h) * (∑ χ, conj (e χ) * conj (χ h)) =
          ∑ χ, conj (δ h) * (conj (e χ) * conj (χ h)) from Finset.mul_sum _ _ _, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [AddChar.add_apply, map_mul]
        ring
      _ = ∑ χ : AddChar H ℂ, ∑ ψ : AddChar H ℂ,
          (conj (e χ) * e ψ) * ∑ h : H, (conj ((χ + δ) h) * ψ h) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by
        simp only [addChar_sum_conj_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_eq_single (χ + δ)]
        · simp [mul_comm]
        · intro ψ _ ne
          exact ite_eq_right (Ne.symm ne)
        · simp
  apply mul_left_cancel₀ count
  rw [← expand]
  simp only [bent, mul_comm _ (Fintype.card H : ℂ), ← Finset.mul_sum]
  have h := addChar_sum_conj_mul δ 0
  simpa only [AddChar.zero_apply, mul_one] using
    congrArg ((Fintype.card H : ℂ) * ·) h

variable [AddCommGroup A] [Fintype A] [AddCommGroup D] [Fintype D]
variable {spectrum : I ↪ AddChar A ℂ}

namespace SpectrumChart

/-- Unit phases and bentness give orthogonal rows of the translated
phase table on a complete character chart. -/
theorem sum_conj_translate_mul_of_bent (side : AddSubgroup A)
    (chart : SpectrumChart spectrum (AddChar side ℂ))
    (restricts : ∀ ψ, chart.read ψ = ψ.compAddMonoidHom side.subtype)
    (phase : I → ℂ)
    (bent : ∀ u, ‖∑ i, phase i * spectrum i u‖ ^ 2 = (Fintype.card I : ℝ))
    (u : A) (s t : I) :
    (∑ x, conj (phase (chart.translate x s) * spectrum (chart.translate x s) u) *
      (phase (chart.translate x t) * spectrum (chart.translate x t) u)) =
        if s = t then (Fintype.card I : ℂ) else 0 := by
  let e (i : I) : ℂ := phase i * spectrum i u
  let e' (χ : AddChar side ℂ) : ℂ := e (chart.coords.symm χ)
  have card : Fintype.card I = Fintype.card side :=
    (Fintype.card_congr chart.coords).trans AddChar.card_eq
  have bent' (h : side) : (∑ χ, e' χ * χ h) * conj (∑ χ, e' χ * χ h) =
      (Fintype.card side : ℂ) := by
    have read : (∑ χ, e' χ * χ h) = ∑ i, phase i * spectrum i (u + h.val) := by
      symm
      apply Fintype.sum_equiv chart.coords
      intro i
      simp only [e', Equiv.symm_apply_apply, e]
      rw [← chart.agrees, restricts, AddChar.compAddMonoidHom_apply,
        AddSubgroup.coe_subtype, AddChar.map_add_eq_mul, mul_assoc]
    rw [read, Complex.mul_conj', ← Complex.ofReal_pow, bent, card, Complex.ofReal_natCast]
  let δ := chart.coords t - chart.coords s
  have reindex : (∑ x, conj (e (chart.translate x s)) * e (chart.translate x t)) =
      ∑ χ, conj (e' χ) * e' (χ + δ) := by
    apply Fintype.sum_equiv (Equiv.addLeft (chart.coords s))
    intro x
    change _ = conj (e (chart.coords.symm (chart.coords s + x))) *
      e (chart.coords.symm (chart.coords s + x + δ))
    have eq₁ : chart.translate x s = chart.coords.symm (chart.coords s + x) := rfl
    have eq₂ : chart.translate x t = chart.coords.symm (chart.coords s + x + δ) := by
      apply chart.coords.injective
      rw [chart.coords_translate, Equiv.apply_symm_apply]
      dsimp only [δ]
      abel
    rw [← eq₁, ← eq₂]
  change (∑ x, conj (e (chart.translate x s)) * e (chart.translate x t)) = _
  rw [reindex, sum_conj_shift_mul_of_bent e' bent', ← card]
  have same : δ = 0 ↔ s = t := by
    rw [show δ = chart.coords t - chart.coords s from rfl, sub_eq_zero, chart.coords.injective.eq_iff]
    exact eq_comm
  exact if_congr same rfl rfl

/-- The mixed chart coefficients at every position have total
squared modulus equal to the cube of the chart cardinality. -/
theorem sum_norm_sq_mixed_coefficients (side : AddSubgroup A)
    (first : SpectrumChart spectrum (AddChar side ℂ)) (second : SpectrumChart spectrum D)
    (restricts : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side.subtype)
    (phase : I → ℂ) (unit : ∀ i, ‖phase i‖ = 1)
    (bent : ∀ u, ‖∑ i, phase i * spectrum i u‖ ^ 2 = (Fintype.card I : ℝ)) (u : A) :
    (∑ p : (AddChar side ℂ) × D, ‖∑ t,
      conj (phase (first.translate p.1 t) * spectrum (first.translate p.1 t) u) *
      conj (phase (second.translate p.2 t) * spectrum (second.translate p.2 t) u) *
      (phase t * spectrum t u)‖ ^ 2) = (Fintype.card I : ℝ) ^ 3 := by
  let e (t : I) := phase t * spectrum t u
  have unit' (t : I) : ‖e t‖ = 1 := by simp only [e, norm_mul, unit, AddChar.norm_apply, mul_one]
  let a (x : AddChar side ℂ) (t : I) := conj (e (first.translate x t))
  let b (y : D) (t : I) := conj (e (second.translate y t)) * e t
  have each (y : D) : (∑ x, ‖∑ t, a x t * b y t‖ ^ 2) = (Fintype.card I : ℝ) ^ 2 := by
    apply Complex.ofReal_injective
    have expand : (∑ x, (∑ s, a x s * b y s) * conj (∑ t, a x t * b y t)) =
        ∑ s, ∑ t, (b y s * conj (b y t)) * ∑ x, a x s * conj (a x t) := by
      calc
        _ = ∑ x, ∑ s, ∑ t, (b y s * conj (b y t)) * (a x s * conj (a x t)) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [map_sum, map_mul]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    have orthogonal (s t : I) : (∑ x, a x s * conj (a x t)) =
        if s = t then (Fintype.card I : ℂ) else 0 := by
      simpa only [a, e, starRingEnd_self_apply] using
        first.sum_conj_translate_mul_of_bent side restricts phase bent u s t
    have square (t : I) : b y t * conj (b y t) = 1 := by
      rw [Complex.mul_conj', show ‖b y t‖ = 1 by simp [b, unit']]
      norm_num
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast, ← Complex.mul_conj']
    rw [expand]
    have eachTerm (s : I) : (∑ t, (b y s * conj (b y t)) * ∑ x, a x s * conj (a x t)) =
        (Fintype.card I : ℂ) := by
      simp only [orthogonal, mul_ite, mul_zero]
      rw [Finset.sum_eq_single s]
      · simp [square]
      · intro t _ ne
        exact ite_eq_right (Ne.symm ne)
      · simp
    simp only [eachTerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two]
  have card : Fintype.card D = Fintype.card I := (Fintype.card_congr second.coords).symm
  simp only [Fintype.sum_prod_type, mul_assoc]
  rw [Finset.sum_comm]
  change (∑ y, ∑ x, ‖∑ t, a x t * b y t‖ ^ 2) = _
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
  ring

end SpectrumChart
end SymPlGH.TwoSorted
