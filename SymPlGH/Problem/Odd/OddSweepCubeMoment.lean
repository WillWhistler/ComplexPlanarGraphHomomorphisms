module

public import SymPlGH.Problem.Odd.OddSweepCubePhase
public import SymPlGH.Problem.Odd.OddSweepMidpointFourier

/-!
# Cubic Fourier expression for the fixed-state sum

A fixed state is an ambient midpoint when the three chart kernels
have trivial intersection. Doubling reindexes the midpoint sum so
that both twists read the same argument of the original Fourier sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

open scoped BigOperators ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- The fourth-power twist times the square of the inverse-square twist. -/
def cubeTwistedMoment (spectrum : I ↪ AddChar A ℂ) (phase : I → ℂ) (u : A) : ℂ :=
  spectrumSum spectrum (fun i => phase i ^ 4) (4 • u) *
    spectrumSum spectrum (fun i => conj (phase i) ^ 2) (- (2 • u)) ^ 2

/-- The fixed-state sum of a cube equals the average of its
pointwise twisted moments. -/
theorem cubeFixedTrace_eq_average_twistedMoments
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) (phase : I → ℂ)
    (intersection : ∀ a, first.read a = 0 → second.read a = 0 → third.read a = 0 → a = 0) :
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    (∑ t : I × I, if step t = t then third.cubeSweepWeight odd phase t ^ 2 else 0) =
      (∑ u : A, cubeTwistedMoment spectrum phase u) / (Fintype.card A : ℂ) := by
  let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
  let weight := third.cubeSweepWeight odd phase
  have unique (t : I × I) (i : I) (midpoint : (2 : ℕ) • spectrum i = spectrum t.1 + spectrum t.2) :
      i = third.hubOfLegs odd t := by
    apply third.read_injective
    apply (oddDouble (third.odd_card odd)).injective
    change (2 : ℕ) • third.read (spectrum i) = (2 : ℕ) • third.read (spectrum (third.hubOfLegs odd t))
    rw [← map_nsmul, midpoint, third.double_read_hubOfLegs odd t]
  have read := fixed_phase_sum_eq_midpoint_fourier spectrum phase (Equiv.refl (I × I))
    (third.hubOfLegs odd) step weight
    (fun t => first.sweep_fixed_iff_midpoint second third odd (first.odd_card odd) (second.odd_card odd) t intersection)
    unique (fun _ => rfl)
  let term (u : A) : ℂ := (∑ i, phase i ^ 4 * spectrum i (2 • u)) *
    (∑ j, conj (phase j) ^ 2 * spectrum j (-u)) * (∑ k, conj (phase k) ^ 2 * spectrum k (-u))
  have oddA : Odd (Nat.card A) := by
    have dualCard : Nat.card (AddChar A ℂ) = Nat.card A := by
      simpa only [Nat.card_eq_fintype_card] using (AddChar.card_eq : Fintype.card (AddChar A ℂ) = Fintype.card A)
    rwa [← dualCard]
  have reindex : (∑ u : A, term u) = ∑ u : A, cubeTwistedMoment spectrum phase u := by
    symm
    apply Fintype.sum_equiv (oddDouble oddA).toEquiv
    intro u
    rw [show (oddDouble oddA).toEquiv u = (2 : ℕ) • u from rfl]
    have four : (2 : ℕ) • ((2 : ℕ) • u) = (4 : ℕ) • u := by rw [← mul_nsmul]
    simp only [term, cubeTwistedMoment, spectrumSum, four, pow_two, mul_assoc]
  dsimp only
  calc
    _ = (∑ t : I × I, @ite ℂ (step t = t) (Classical.propDecidable _)
          (weight t ^ 2) 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : first.sweep second third odd (first.odd_card odd) (second.odd_card odd) t = t <;>
        simp only [step, weight, h, ite_true, ite_false]
    _ = (∑ u : A, term u) / (Fintype.card A : ℂ) := read
    _ = _ := by rw [reindex]

/-- At odd ambient order, a common nonzero multiple of integer signs
cannot give a zero fixed-state sum. -/
theorem cubeFixedTrace_ne_zero_of_signed_moments
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) (phase : I → ℂ)
    (intersection : ∀ a, first.read a = 0 → second.read a = 0 → third.read a = 0 → a = 0)
    (scale : ℂ) (nonzero : scale ≠ 0) (sign : A → ℤ)
    (signed : ∀ u, sign u = 1 ∨ sign u = -1)
    (moments : ∀ u, cubeTwistedMoment spectrum phase u = scale * (sign u : ℂ)) :
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    (∑ t : I × I, if step t = t then third.cubeSweepWeight odd phase t ^ 2 else 0) ≠ 0 := by
  dsimp only
  rw [cubeFixedTrace_eq_average_twistedMoments first second third odd phase intersection]
  simp only [moments, ← Finset.mul_sum, ← Int.cast_sum]
  have oddA : Odd (Fintype.card A) := by
    simpa only [Nat.card_eq_fintype_card, AddChar.card_eq] using odd
  have count : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := A)
  exact div_ne_zero (mul_ne_zero nonzero (Int.cast_ne_zero.mpr (sum_signs_ne_zero_of_odd_card sign signed oddA))) count

end SymPlGH.TwoSorted.SpectrumChart
