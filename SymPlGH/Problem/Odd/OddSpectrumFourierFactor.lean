module

public import SymPlGH.Problem.Odd.OddSpectrumChartMass
public import SymPlGH.Problem.Odd.OddSweepCharacterBasis

/-!
# Fourier factorization at a periodic chart

A periodic Fourier multiplier has inverse coefficients in the
kernel of character restriction. Convolution with the spectrum
then reads one spectrum representative in each coset.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]

/-- The Fourier sum of a measure on the character group. -/
def spectrumFourier (μ : AddChar A ℂ → ℂ) (u : A) : ℂ :=
  ∑ χ, μ χ * conj (χ u)

/-- Pairing the spectrum Fourier transform of a function on characters with a character gives the
    group order times the function value at that character. -/
theorem sum_spectrumFourier_character (μ : AddChar A ℂ → ℂ) (χ : AddChar A ℂ) :
    (∑ u, spectrumFourier μ u * χ u) = (Fintype.card A : ℂ) * μ χ := by
  simp only [spectrumFourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner (ψ : AddChar A ℂ) :
      (∑ u, μ ψ * conj (ψ u) * χ u) =
        if ψ = χ then μ ψ * (Fintype.card A : ℂ) else 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, addChar_sum_conj_mul, mul_ite, mul_zero]
  simp only [inner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_comm _ _

/-- Parseval with the unnormalized Fourier convention for the measure. -/
theorem sum_norm_sq_spectrumFourier (μ : AddChar A ℂ → ℂ) :
    (∑ u, ‖spectrumFourier μ u‖ ^ 2) =
      (Fintype.card A : ℝ) * ∑ χ, ‖μ χ‖ ^ 2 := by
  have values :
      (∑ u, spectrumFourier μ u * conj (spectrumFourier μ u)) =
      (Fintype.card A : ℂ) * ∑ χ, μ χ * conj (μ χ) := by
    calc
      _ = ∑ u, ∑ χ, μ χ * conj (χ u) * conj (spectrumFourier μ u) := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_mul _ _ _
      _ = ∑ χ, μ χ * conj (∑ u, spectrumFourier μ u * χ u) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro χ _
        simp only [map_sum, map_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by
        simp only [sum_spectrumFourier_character, map_mul, map_natCast, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.mul_conj'] using values

/-- Constant total transformed energy determines the sum of the
fibre masses before transformation. -/
theorem sum_spectrumFibreMass_of_constant_energy {K T : Type*} [Fintype K] [Fintype T]
    (split : AddChar A ℂ ≃ I × K) (location : T → I → I × K) (weight : T → I → ℂ)
    (energy : ℝ)
    (full : ∀ u, (∑ t, ‖spectrumFourier
      (fun χ => spectrumFibreSum (location t) (weight t) (split χ)) u‖ ^ 2) = energy) :
    (∑ t, spectrumFibreMass (location t) (weight t)) = energy := by
  let μ (t : T) (χ : AddChar A ℂ) := spectrumFibreSum (location t) (weight t) (split χ)
  have each (t : T) :
      (∑ u, ‖spectrumFourier (μ t) u‖ ^ 2) =
      (Fintype.card A : ℝ) * spectrumFibreMass (location t) (weight t) := by
    rw [sum_norm_sq_spectrumFourier]
    exact congrArg ((Fintype.card A : ℝ) * ·) (split.sum_comp
      (fun p => ‖spectrumFibreSum (location t) (weight t) p‖ ^ 2))
  have total : (∑ t, ∑ u, ‖spectrumFourier (μ t) u‖ ^ 2) = (Fintype.card A : ℝ) * energy := by
    rw [Finset.sum_comm]
    simp only [μ, full, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [each, ← Finset.mul_sum] at total
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := A)) total

private theorem sum_character_eq_zero_of_periodic (H : AddSubgroup A) (multiplier : A → ℂ)
    (periodic : ∀ x h, h ∈ H → multiplier (x + h) = multiplier x)
    (χ : AddChar A ℂ) (outside : χ.compAddMonoidHom H.subtype ≠ 0) :
    (∑ x, multiplier x * χ x) = 0 := by
  obtain ⟨h, different⟩ := AddChar.ne_one_iff.mp outside
  have live : χ h.val ≠ 1 := different
  have shift := Equiv.sum_comp (Equiv.addRight h.val) (fun x => multiplier x * χ x)
  change (∑ x, multiplier (x + h.val) * χ (x + h.val)) = ∑ x, multiplier x * χ x at shift
  simp only [periodic _ _ h.property, AddChar.map_add_eq_mul, ← mul_assoc, ← Finset.sum_mul] at shift
  have zero : (∑ x, multiplier x * χ x) * (χ h.val - 1) = 0 := by
    rw [mul_sub, shift, mul_one, sub_self]
  exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr live)

namespace SpectrumChart

variable {spectrum : I ↪ AddChar A ℂ}

/-- A Fourier product whose multiplier is periodic on a side has
one phase factor and one kernel coefficient in the chart split. -/
theorem exists_factor_of_periodic_fourier_product (H : AddSubgroup A)
    (chart : SpectrumChart spectrum (AddChar H ℂ))
    (restricts : ∀ ψ, chart.read ψ = ψ.compAddMonoidHom H.subtype)
    (μ : AddChar A ℂ → ℂ) (phase : I → ℂ) (multiplier : A → ℂ)
    (periodic : ∀ x h, h ∈ H → multiplier (x + h) = multiplier x)
    (product : ∀ u, spectrumFourier μ u = multiplier u *
      ∑ i, phase i * conj (spectrum i u)) :
    ∃ coeff : chart.read.ker → ℂ, ∀ v : I × chart.read.ker,
      μ (chart.split.symm v) = phase v.1 * coeff v.2 := by
  let inverse (ψ : AddChar A ℂ) : ℂ :=
    (∑ u, multiplier u * ψ u) / (Fintype.card A : ℂ)
  have outside (ψ : AddChar A ℂ) (different : chart.read ψ ≠ 0) : inverse ψ = 0 := by
    have read : ψ.compAddMonoidHom H.subtype ≠ 0 := fun q => different ((restricts ψ).trans q)
    change (∑ u, multiplier u * ψ u) / (Fintype.card A : ℂ) = 0
    rw [sum_character_eq_zero_of_periodic H multiplier periodic ψ read, zero_div]
  have count : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have convolution (ψ : AddChar A ℂ) : μ ψ = ∑ i, phase i * inverse (ψ - spectrum i) := by
    have expand :
        (∑ u, spectrumFourier μ u * ψ u) =
          ∑ i, phase i * ∑ u, multiplier u * (ψ - spectrum i) u := by
      calc
        _ = ∑ u, ∑ i, phase i * (multiplier u * (ψ - spectrum i) u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [product, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [AddChar.sub_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
          ring
        _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    calc
      _ = (∑ u, spectrumFourier μ u * ψ u) / (Fintype.card A : ℂ) := by
        rw [sum_spectrumFourier_character, mul_comm (Fintype.card A : ℂ),
          mul_div_cancel_right₀ _ count]
      _ = _ := by rw [expand, Finset.sum_div]; simp only [inverse, mul_div_assoc]
  refine ⟨fun c => inverse c.val, ?_⟩
  rintro ⟨i, a⟩
  let ψ := spectrum i + a.val
  change μ ψ = phase i * inverse a.val
  rw [convolution, Finset.sum_eq_single i]
  · have diff : ψ - spectrum i = a.val := by dsimp only [ψ]; abel
    rw [diff]
  · intro j _ ne
    have read : chart.read (ψ - spectrum j) ≠ 0 := by
      change chart.read (spectrum i + a.val - spectrum j) ≠ 0
      rw [map_sub, map_add, chart.agrees, chart.agrees, show chart.read a.val = 0 from a.property, add_zero]
      exact sub_ne_zero.mpr (fun h => ne (chart.coords.injective h.symm))
    rw [outside _ read, mul_zero]
  · simp

/-- Bentness converts periodicity of the mixed Fourier product into
the exact one-chart factor for the original measure. -/
theorem exists_factor_of_bent_periodic_fourier_product [Nonempty I] (H : AddSubgroup A)
    (chart : SpectrumChart spectrum (AddChar H ℂ))
    (restricts : ∀ ψ, chart.read ψ = ψ.compAddMonoidHom H.subtype)
    (μ : AddChar A ℂ → ℂ) (phase : I → ℂ)
    (bent : ∀ u, ‖∑ i, phase i * spectrum i u‖ ^ 2 = (Fintype.card I : ℝ))
    (periodic : ∀ x h, h ∈ H →
      spectrumFourier μ (x + h) * (∑ i, phase i * spectrum i (x + h)) =
        spectrumFourier μ x * (∑ i, phase i * spectrum i x)) :
    ∃ coeff : chart.read.ker → ℂ, ∀ v : I × chart.read.ker,
      μ (chart.split.symm v) = conj (phase v.1) * coeff v.2 := by
  let G (x : A) : ℂ := ∑ i, phase i * spectrum i x
  let multiplier (x : A) : ℂ := spectrumFourier μ x * G x / (Fintype.card I : ℂ)
  have count : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply exists_factor_of_periodic_fourier_product H chart restricts μ (fun i => conj (phase i))
    multiplier
  · intro x h live
    exact congrArg (· / (Fintype.card I : ℂ)) (periodic x h live)
  · intro x
    have read : (∑ i, conj (phase i) * conj (spectrum i x)) = conj (G x) := by
      simp [G, map_sum, map_mul]
    have square : G x * conj (G x) = (Fintype.card I : ℂ) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
      rw [show ‖G x‖ ^ 2 = (Fintype.card I : ℝ) from bent x, Complex.ofReal_natCast]
    rw [read]
    change _ = (spectrumFourier μ x * G x / (Fintype.card I : ℂ)) * conj (G x)
    rw [div_mul_eq_mul_div, mul_assoc, square, mul_div_cancel_right₀ _ count]

end SpectrumChart
end SymPlGH.TwoSorted
