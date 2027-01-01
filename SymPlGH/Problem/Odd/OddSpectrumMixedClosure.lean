module

public import SymPlGH.Problem.Odd.OddSpectrumMixedEnergy
public import SymPlGH.Problem.Odd.OddSpectrumMixedExpansion

/-!
# Mixed differences and phase closure of chart parallelograms

Bentness supplies the full total Fourier mass. Periodicity in the
third side then completes every parallelogram with one support
defect and one phase defect. Conversely these two defects determine
a periodic mixed coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

open scoped BigOperators ComplexConjugate Classical

variable {A I C D F : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable [AddCommGroup C] [AddCommGroup D] [AddCommGroup F]
variable {spectrum : I ↪ AddChar A ℂ}

/-- Closure with both a constant kernel defect and a constant phase
relation for every pair of translations. -/
def ClosesWithPhase (first : SpectrumChart spectrum C) (second : SpectrumChart spectrum D)
    (third : SpectrumChart spectrum F) (phase : I → ℂ) : Prop :=
  ∀ x y, ∃ a : third.read.ker, ∃ e : I ≃ I, ∃ w : ℂ,
    (∀ t, spectrum (e t) = first.corner second x y t - a.val) ∧
    (∀ t, first.cornerWeight second phase x y t = conj (phase (e t)) * w)

omit [Fintype A] [Fintype I] in
/-- A closure with phase is in particular a closure. -/
theorem ClosesWithPhase.closes_with {first : SpectrumChart spectrum C}
    {second : SpectrumChart spectrum D} {third : SpectrumChart spectrum F} {phase : I → ℂ}
    (closure : first.ClosesWithPhase second third phase) : first.ClosesWith second third := by
  intro x y
  obtain ⟨a, e, _, completed, _⟩ := closure x y
  exact ⟨a.val, a.property, fun t => ⟨e t, completed t⟩⟩

private theorem spectrumFourier_fibreSum_eq {K : Type*} [Fintype K]
    (split : AddChar A ℂ ≃ I × K) (points : I → AddChar A ℂ) (weight : I → ℂ) (u : A) :
    spectrumFourier (fun χ => spectrumFibreSum (split ∘ points) weight (split χ)) u =
      ∑ t, weight t * conj (points t u) := by
  calc
    _ = ∑ p : I × K, (∑ t, if split (points t) = p then weight t else 0) * conj (split.symm p u) := by
      unfold spectrumFourier
      apply Fintype.sum_equiv split
      intro χ
      simp only [spectrumFibreSum, Function.comp_apply, Equiv.symm_apply_apply]
    _ = ∑ t, ∑ p : I × K, (if split (points t) = p then weight t else 0) * conj (split.symm p u) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_eq_single (split (points t))]
      · simp only [ite_true, Equiv.symm_apply_apply]
      · intro p _ different
        exact ite_eq_right (Ne.symm different)
      · simp

/-- For a unit phase vector with bent Fourier sum, mixed periodicity
on a third side is equivalent to simultaneous support and phase
closure in that chart. -/
theorem mixedPeriodic_iff_closesWithPhase (side₁ side₂ side₃ : AddSubgroup A)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (phase : I → ℂ) (unit : ∀ t, ‖phase t‖ = 1)
    (bent : ∀ u, ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ)) :
    (∀ (a : side₁) (b : side₂) (u : A) (h : side₃),
      mixedDifference (spectrumSum spectrum phase) a.val b.val (u + h.val) =
        mixedDifference (spectrumSum spectrum phase) a.val b.val u) ↔
      first.ClosesWithPhase second third phase := by
  let G := spectrumSum spectrum phase
  let Q (u : A) (x : AddChar side₁ ℂ) (y : AddChar side₂ ℂ) :=
    first.mixedCoefficient second phase x y u * G u
  have expand (u : A) (a : side₁) (b : side₂) :
      mixedDifference G a.val b.val u = ∑ x, ∑ y, (conj (x a) * conj (y b)) * Q u x y :=
    mixedDifference_eq_sum_coefficients side₁ side₂ first second restrict₁ restrict₂ phase u a b
  constructor
  · intro periodic
    have coefficients (u : A) (h : side₃) : Q (u + h.val) = Q u := by
      apply mixed_character_expansion_injective
      intro a b
      rw [← expand, ← expand]
      exact periodic a b u h
    let _ : Nonempty I := ⟨first.coords.symm 0⟩
    let location (p : AddChar side₁ ℂ × AddChar side₂ ℂ) (t : I) :=
      third.split (first.corner second p.1 p.2 t)
    let weight (p : AddChar side₁ ℂ × AddChar side₂ ℂ) (t : I) :=
      first.cornerWeight second phase p.1 p.2 t
    let μ (p : AddChar side₁ ℂ × AddChar side₂ ℂ) (χ : AddChar A ℂ) :=
      spectrumFibreSum (location p) (weight p) (third.split χ)
    have read (p : AddChar side₁ ℂ × AddChar side₂ ℂ) (u : A) :
        spectrumFourier (μ p) u = first.mixedCoefficient second phase p.1 p.2 u := by
      rw [mixedCoefficient_eq_sum_corner]
      exact spectrumFourier_fibreSum_eq third.split (first.corner second p.1 p.2) (weight p) u
    have factor (p : AddChar side₁ ℂ × AddChar side₂ ℂ) :
        ∃ defects : third.read.ker → ℂ, ∀ v : I × third.read.ker,
          spectrumFibreSum (location p) (weight p) v = conj (phase v.1) * defects v.2 := by
      have mixed (x h : A) (live : h ∈ side₃) :
          spectrumFourier (μ p) (x + h) * G (x + h) = spectrumFourier (μ p) x * G x := by
        rw [read, read]
        exact congrFun (congrFun (coefficients x ⟨h, live⟩) p.1) p.2
      obtain ⟨defects, factors⟩ :=
        exists_factor_of_bent_periodic_fourier_product side₃ third restrict₃ (μ p) phase bent mixed
      refine ⟨defects, fun v => ?_⟩
      simpa only [μ, Equiv.apply_symm_apply] using factors v
    choose defects factor_eq using factor
    have mass : ∑ p, spectrumFibreMass (location p) (weight p) = (Fintype.card I : ℝ) ^ 3 := by
      apply sum_spectrumFibreMass_of_constant_energy third.split
      intro u
      change (∑ p, ‖spectrumFourier (μ p) u‖ ^ 2) = _
      simp only [read]
      exact first.sum_norm_sq_mixed_coefficients side₁ second restrict₁ phase unit bent u
    have nonzero (i : I) : conj (phase i) ≠ 0 := by
      have live : phase i ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
      simpa using live
    intro x y
    obtain ⟨a, e, support, phase_eq⟩ := exists_completed_corner_of_factored_mass first second third
      weight (fun i => conj (phase i)) defects nonzero
      (fun p t => by simp [weight, cornerWeight, unit]) factor_eq mass x y
    exact ⟨a, e, defects (x, y) a, support, phase_eq⟩
  · intro closure a b u h
    rw [expand, expand]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    obtain ⟨d, e, w, support, phase_eq⟩ := closure x y
    have coeff (v : A) : Q v x y = w * conj (d.val v) * (Fintype.card I : ℂ) := by
      have corner_eq (t : I) : first.corner second x y t = spectrum (e t) + d.val :=
        (sub_eq_iff_eq_add.mp (support t).symm)
      have readout : first.mixedCoefficient second phase x y v = w * conj (d.val v) * conj (G v) := by
        rw [mixedCoefficient_eq_sum_corner]
        have read (t : I) : first.cornerWeight second phase x y t *
            conj (first.corner second x y t v) =
            (w * conj (d.val v)) * (conj (phase (e t)) * conj (spectrum (e t) v)) := by
          rw [phase_eq, corner_eq, AddChar.add_apply, map_mul]
          ring
        simp only [read, ← Finset.mul_sum]
        congr 1
        simp only [G, spectrumSum, map_sum, map_mul]
        exact e.sum_comp (fun t => conj (phase t) * conj (spectrum t v))
      have square : G v * conj (G v) = (Fintype.card I : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, show ‖G v‖ ^ 2 = _ from bent v,
          Complex.ofReal_natCast]
      change first.mixedCoefficient second phase x y v * G v = _
      rw [readout, mul_assoc, mul_comm (conj (G v)), square]
    have kernelChar : d.val h.val = 1 := by
      have kernel : d.val.compAddMonoidHom side₃.subtype = 0 := (restrict₃ d.val).symm.trans d.property
      exact congrArg (fun χ : AddChar side₃ ℂ => χ h) kernel
    rw [coeff, coeff, AddChar.map_add_eq_mul, kernelChar, mul_one]

end SymPlGH.TwoSorted.SpectrumChart
