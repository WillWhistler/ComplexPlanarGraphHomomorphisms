module

public import SymPlGH.Paper.Section46MatchgateCyclesCorollaryCore

/-!
# Weighted traces and the support after cancellation
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {h : ℕ}

/-- A test function summed on the spectra with each block weighted by its coefficient. -/
def spectralTest (c : Fin h → ℂ) (s : Fin h → Multiset ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑ g, c g * ((s g).map f).sum

private theorem test_expansion (c : Fin h → ℂ) (s : Fin h → Multiset ℂ) (f : ℂ → ℂ)
    {S : Finset ℂ} (hs : ∀ g, ∀ x ∈ s g, x ∈ S) :
    spectralTest c s f = ∑ x ∈ S, (∑ g, c g * ((s g).count x : ℂ)) * f x := by
  simp only [spectralTest, Finset.sum_mul]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset
  · intro x hx
    exact hs g x (Multiset.mem_toFinset.mp hx)
  · intro x _ hx
    rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))]
    simp

/-- A recurrence of all sufficiently large moments constrains the support after cancellation.
The coefficients may be arbitrary complex numbers. -/
theorem spectralTest_eq_of_recurrence (c : Fin h → ℂ) (s : Fin h → Multiset ℂ)
    (hs : ∀ g, ∀ x ∈ s g, x ≠ 0) (d p₀ : ℕ) (μ : ℂ)
    (hrec : ∀ p ≥ p₀, spectralTest c s (· ^ (p + d)) = μ * spectralTest c s (· ^ p))
    (f f' : ℂ → ℂ) (hff' : ∀ x : ℂ, x ^ d = μ → f x = f' x) :
    spectralTest c s f = spectralTest c s f' := by
  let S := Finset.univ.biUnion fun g => (s g).toFinset
  let a := fun x : ℂ => ∑ g, c g * ((s g).count x : ℂ)
  have hS : ∀ g, ∀ x ∈ s g, x ∈ S := fun g x hx =>
    Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Multiset.mem_toFinset.mpr hx⟩
  have hne : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hx
    exact hs g x (Multiset.mem_toFinset.mp hg)
  have he (φ : ℂ → ℂ) : spectralTest c s φ = ∑ x ∈ S, a x * φ x :=
    test_expansion c s φ hS
  have hz := SymPlGH.coeff_eq_zero_of_bounded_powerSums_eq_zero S
      (fun x => a x * (x ^ d - μ) * x ^ p₀) hne (by
    intro p _ _
    have e := hrec (p₀ + p) (by omega)
    rw [he, he, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    rw [← e]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [pow_add]
    ring)
  rw [he, he]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hμ : x ^ d = μ
  · rw [hff' x hμ]
  · have hzero := (mul_eq_zero.mp (hz x hx)).resolve_right (pow_ne_zero _ (hne x hx))
    rw [(mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hμ), zero_mul, zero_mul]

variable {ι : Fin h → Type} [∀ g, Fintype (ι g)] [∀ g, DecidableEq (ι g)]

/-- Positive moments of the combined spectrum equal the weighted traces. -/
theorem spectralTest_pow (c : Fin h → ℂ) (A : ∀ g, Matrix (ι g) (ι g) ℂ) {p : ℕ} (hp : 0 < p) :
    spectralTest c (fun g => nonzeroSpectrum (A g)) (· ^ p) =
      ∑ g, c g * ((A g) ^ p).trace := by
  simp only [spectralTest, trace_pow_eq_sum_nonzeroSpectrum _ hp.ne']

/-- The total mass is forced even if contributions at some eigenvalues cancel exactly. -/
theorem weighted_mass (c : Fin h → ℂ) (A : ∀ g, Matrix (ι g) (ι g) ℂ) {μ t : ℂ} (hμ : μ ≠ 0)
    (he : ∀ p : ℕ, 2 ≤ p → ∑ g, c g * ((A g) ^ p).trace = t * μ ^ p) :
    ∑ g, c g * ((nonzeroSpectrum (A g)).card : ℂ) = t := by
  let s := fun g => nonzeroSpectrum (A g)
  have hm (p : ℕ) (hp : 2 ≤ p) : spectralTest c s (· ^ p) = t * μ ^ p :=
    (spectralTest_pow c A (show 0 < p by omega)).trans (he p hp)
  have ht := spectralTest_eq_of_recurrence c s (fun g _ hx => mem_nonzeroSpectrum_ne_zero (A g) hx)
    1 2 μ (by
      intro p hp
      rw [hm _ (by omega), hm _ hp, pow_succ]
      ring)
    (· ^ 2) (fun _ => μ ^ 2) (by intro x hx; rw [pow_one] at hx; rw [hx])
  rw [hm _ le_rfl] at ht
  apply mul_right_cancel₀ (pow_ne_zero 2 hμ)
  rw [ht, Finset.sum_mul]
  simp [spectralTest, s, mul_assoc]

end SymPlGH.Paper.MatchgateCycles.Weighted

