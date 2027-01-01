module

public import SymPlGH.Problem.Odd.OddCyclotomicBentRootSums
public import SymPlGH.Problem.Odd.OddSweepCubeMoment
public import Mathlib.GroupTheory.PGroup

/-!
# The signed moment of a prime-power cube

The Fourier summands are roots at the phase period. A chart has
prime-power cardinality because its readout is a quotient of the
ambient dual. The signed-moment result then applies to the phases
of the physical cube and determines the nonzero fixed-state sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

open scoped BigOperators ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

private theorem exists_card_eq_pow_of_cube_period {p k : ℕ} [Fact p.Prime]
    (chart : SpectrumChart spectrum (AddChar side₃ ℂ))
    (ambientPeriod : ∀ u : A, (p ^ (k + 1)) • u = 0) :
    ∃ b : ℕ, Fintype.card I = p ^ b := by
  have pGroup : IsPGroup p (Multiplicative A) := by
    intro u
    exact ⟨k + 1, show (p ^ (k + 1)) • u.toAdd = 0 from ambientPeriod u.toAdd⟩
  obtain ⟨n, size⟩ := pGroup.exists_card_eq
  have dualCard : Nat.card (AddChar A ℂ) = p ^ n := by
    have sizeA : Nat.card A = p ^ n := size
    simpa only [Nat.card_eq_fintype_card, AddChar.card_eq] using sizeA
  have cardDvd : Nat.card (AddChar side₃ ℂ) ∣ Nat.card (AddChar A ℂ) :=
    AddSubgroup.card_dvd_of_surjective (f := chart.read) fun a =>
      ⟨spectrum (chart.coords.symm a), by rw [chart.agrees, Equiv.apply_symm_apply]⟩
  rw [dualCard] at cardDvd
  obtain ⟨b, _, card⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp cardDvd
  refine ⟨b, (Fintype.card_congr chart.coords).trans ?_⟩
  simpa only [Nat.card_eq_fintype_card] using card

/-- The actual pointwise cube moments have a common nonzero scale
and a sign at each ambient point. -/
theorem exists_signed_cube_moments {p k : ℕ} [Fact p.Prime]
    (chart : SpectrumChart spectrum (AddChar side₃ ℂ))
    (oddPeriod : Odd (p ^ (k + 1))) (phase : I → ℂ)
    (phasePeriod : ∀ i, phase i ^ (p ^ (k + 1)) = 1)
    (ambientPeriod : ∀ u : A, (p ^ (k + 1)) • u = 0)
    (bent : ∀ u, ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ)) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∃ sign : A → ℤ,
      (∀ u, sign u = 1 ∨ sign u = -1) ∧
      ∀ u, cubeTwistedMoment spectrum phase u = scale * (sign u : ℂ) := by
  obtain ⟨b, card⟩ := exists_card_eq_pow_of_cube_period chart ambientPeriod
  let term (u : A) (i : I) := phase i * spectrum i u
  have period (u : A) (i : I) : term u i ^ (p ^ (k + 1)) = 1 := by
    simp only [term, mul_pow, phasePeriod, one_mul, ← AddChar.map_nsmul_eq_pow,
      ambientPeriod, AddChar.map_zero_eq_one]
  have bent' (u : A) : ‖∑ i, term u i‖ ^ 2 = (p : ℝ) ^ b := by
    rw [show (∑ i, term u i) = spectrumSum spectrum phase u from rfl, bent, card, Nat.cast_pow]
  obtain ⟨scale, live, sign, signed, value⟩ := exists_signed_moments_of_bent_root_sums oddPeriod b term period bent'
  refine ⟨scale, live, sign, signed, fun u => ?_⟩
  simpa only [term, mul_pow, map_mul, cubeTwistedMoment, spectrumSum, AddChar.map_neg_eq_conj,
    AddChar.map_nsmul_eq_pow, map_pow] using value u

/-- The exact cyclotomic phases of a nontrivial bent cube provide
the fixed-state sum needed for its prism obstruction. -/
theorem cubeFixedTrace_ne_zero_of_prime_power {p k : ℕ} [Fact p.Prime]
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) (oddPeriod : Odd (p ^ (k + 1))) (phase : I → ℂ)
    (phasePeriod : ∀ i, phase i ^ (p ^ (k + 1)) = 1)
    (ambientPeriod : ∀ u : A, (p ^ (k + 1)) • u = 0)
    (bent : ∀ u, ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ))
    (intersection : ∀ a, first.read a = 0 → second.read a = 0 → third.read a = 0 → a = 0) :
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    (∑ t : I × I, if step t = t then third.cubeSweepWeight odd phase t ^ 2 else 0) ≠ 0 := by
  obtain ⟨scale, live, sign, signed, moments⟩ :=
    third.exists_signed_cube_moments oddPeriod phase phasePeriod ambientPeriod bent
  exact first.cubeFixedTrace_ne_zero_of_signed_moments second third odd phase intersection
    scale live sign signed moments

end SymPlGH.TwoSorted.SpectrumChart
