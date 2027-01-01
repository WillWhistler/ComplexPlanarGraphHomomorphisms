module

public import SymPlGH.Problem.Odd.OddCyclotomicMomentSigns
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Twisted moments of bent sums of roots of unity

Each summand lifts to an integral element of one cyclotomic field.
The inverse-root automorphism gives the complex conjugate under
any embedding. A fixed squared modulus at one place therefore
provides the relative product and all infinite-place moduli.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open NumberField Polynomial
open scoped BigOperators ComplexConjugate Classical Cyclotomic

private theorem exists_integral_root_preimage {K : Type*} [Field K] {N : ℕ} [NeZero N]
    {ζ : K} (primitive : IsPrimitiveRoot ζ N) (e : K →+* ℂ) {z : ℂ} (period : z ^ N = 1) :
    ∃ a : 𝓞 K, (a : K) ^ N = 1 ∧ e (a : K) = z := by
  obtain ⟨j, _, rfl⟩ := (primitive.map_of_injective e.injective).eq_pow_of_pow_eq_one period
  refine ⟨primitive.toInteger ^ j, ?_, ?_⟩
  · change ((algebraMap (𝓞 K) K) (primitive.toInteger ^ j)) ^ N = 1
    rw [map_pow]
    change (ζ ^ j) ^ N = 1
    rw [pow_right_comm, primitive.pow_eq_one, one_pow]
  · change e ((algebraMap (𝓞 K) K) (primitive.toInteger ^ j)) = e ζ ^ j
    rw [map_pow]
    change e (ζ ^ j) = e ζ ^ j
    exact map_pow e ζ j

private theorem inverse_of_complex_root_eq_conj {N : ℕ} (positive : 0 < N) {z : ℂ}
    (period : z ^ N = 1) : z⁻¹ = conj z :=
  Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one period positive.ne')

/-- At odd prime-power conductor, equal prime-power squared moduli
of sums of roots give one nonzero scale for all the twisted moments. -/
theorem exists_signed_moments_of_bent_root_sums {U I : Type*} [Nonempty U] [Fintype I]
    {p k : ℕ} [Fact p.Prime] (odd : Odd (p ^ (k + 1))) (b : ℕ) (term : U → I → ℂ)
    (period : ∀ u i, term u i ^ (p ^ (k + 1)) = 1)
    (bent : ∀ u, ‖∑ i, term u i‖ ^ 2 = (p : ℝ) ^ b) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∃ sign : U → ℤ, (∀ u, sign u = 1 ∨ sign u = -1) ∧ ∀ u,
      (∑ i, term u i ^ 4) * (∑ i, conj (term u i) ^ 2) ^ 2 = scale * (sign u : ℂ) := by
  let N := p ^ (k + 1)
  let K := CyclotomicField N ℚ
  have positive : 0 < N := odd.pos
  let _ : NeZero N := NeZero.of_pos positive
  let _ : NeZero (N : ℚ) := ⟨by exact_mod_cast positive.ne'⟩
  let _ : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  let e : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let ζ := IsCyclotomicExtension.zeta N ℚ K
  have primitive : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ K
  let hirr := Polynomial.cyclotomic.irreducible_rat (n := N) odd.pos
  let σ₀ : K ≃ₐ[ℚ] K := IsCyclotomicExtension.fromZetaAut primitive.inv hirr
  let σ₄ : K ≃ₐ[ℚ] K := IsCyclotomicExtension.fromZetaAut
    (primitive.pow_of_coprime 4 (odd.coprime_two_left.pow_left 2)) hirr
  let σ₂ : K ≃ₐ[ℚ] K := IsCyclotomicExtension.fromZetaAut
    (primitive.pow_of_coprime 2 odd.coprime_two_left).inv hirr
  have action₀ : σ₀ ζ = ζ ^ (-1 : ℤ) := by
    rw [zpow_neg_one]
    exact IsCyclotomicExtension.fromZetaAut_spec primitive.inv hirr
  have action₄ : σ₄ ζ = ζ ^ (4 : ℤ) := by
    rw [show ζ ^ (4 : ℤ) = ζ ^ (4 : ℕ) from zpow_natCast _ 4]
    exact IsCyclotomicExtension.fromZetaAut_spec
      (primitive.pow_of_coprime 4 (odd.coprime_two_left.pow_left 2)) hirr
  have action₂ : σ₂ ζ = ζ ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
    exact IsCyclotomicExtension.fromZetaAut_spec (primitive.pow_of_coprime 2 odd.coprime_two_left).inv hirr
  have lifted (u : U) (i : I) : ∃ a : 𝓞 K, (a : K) ^ N = 1 ∧ e (a : K) = term u i :=
    exists_integral_root_preimage primitive e (period u i)
  choose a periodField embedded using lifted
  let g (u : U) : 𝓞 K := ∑ i, a u i
  have embeddedSum (u : U) : e (g u : K) = ∑ i, term u i := by
    change e ((algebraMap (𝓞 K) K) (∑ i, a u i)) = _
    simp only [map_sum, embedded]
  have twist (f : K →+* ℂ) (σ : K ≃ₐ[ℚ] K) (j : ℤ) (action : σ ζ = ζ ^ j) (u : U) :
      f (σ (g u : K)) = ∑ i, (f (a u i : K)) ^ j := by
    change f (σ ((algebraMap (𝓞 K) K) (∑ i, a u i))) = _
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have root := zpow_action_of_primitive_root N ζ primitive σ.toRingEquiv j action (a u i : K)
      (periodField u i)
    rw [show σ ((a u i : 𝓞 K) : K) = ((a u i : 𝓞 K) : K) ^ j from root, map_zpow₀]
  have invRoot (f : K →+* ℂ) (u : U) (i : I) : (f (a u i : K))⁻¹ = conj (f (a u i : K)) :=
    inverse_of_complex_root_eq_conj odd.pos (by rw [← map_pow, periodField, map_one])
  have conjugateSum (f : K →+* ℂ) (u : U) : f (σ₀ (g u : K)) = conj (f (g u : K)) := by
    rw [twist f σ₀ (-1) action₀]
    change _ = conj (f ((algebraMap (𝓞 K) K) (∑ i, a u i)))
    simp only [map_sum, zpow_neg_one, invRoot]
  have relativeField (u : U) : (g u : K) * σ₀ (g u : K) = (p : K) ^ b := by
    apply e.injective
    rw [map_mul, conjugateSum]
    rw [Complex.mul_conj', ← Complex.ofReal_pow, embeddedSum, bent, Complex.ofReal_pow,
      Complex.ofReal_natCast, map_pow, map_natCast]
  have relative (u : U) : g u * galRestrict ℤ ℚ K (𝓞 K) σ₀ (g u) = (p : 𝓞 K) ^ b := by
    apply RingOfIntegers.ext
    change (algebraMap (𝓞 K) K) (g u * galRestrict ℤ ℚ K (𝓞 K) σ₀ (g u)) =
      (algebraMap (𝓞 K) K) ((p : 𝓞 K) ^ b)
    rw [map_mul, algebraMap_galRestrict_apply, map_pow, map_natCast]
    exact relativeField u
  have normSq (f : K →+* ℂ) (u : U) : ‖f (g u : K)‖ ^ 2 = (p : ℝ) ^ b := by
    have normed := congrArg f (relativeField u)
    rw [map_mul, conjugateSum, Complex.mul_conj', map_pow, map_natCast] at normed
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow, Complex.ofReal_natCast] using normed
  let base : U := Classical.choice inferInstance
  have moduli (u : U) (f : K →+* ℂ) : ‖f (g u : K)‖ = ‖f (g base : K)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((normSq f u).trans (normSq f base).symm)
  obtain ⟨scale, live, sign, signed, read⟩ := exists_cyclotomic_moment_signs
    (p := p) (k := k) base g odd b σ₀ relative moduli ζ primitive
    σ₄.toRingEquiv σ₂.toRingEquiv action₄ action₂
  have fourthSum (u : U) : e (σ₄ (g u : K)) = ∑ i, term u i ^ 4 := by
    rw [twist e σ₄ 4 action₄]
    simp only [embedded, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
  have invSquareSum (u : U) : e (σ₂ (g u : K)) = ∑ i, conj (term u i) ^ 2 := by
    rw [twist e σ₂ (-2) action₂]
    simp only [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast,
      ← inv_pow, invRoot]
    simp only [embedded]
  refine ⟨e scale, (map_ne_zero e).mpr live, sign, signed, fun u => ?_⟩
  rw [← fourthSum, ← invSquareSum, ← map_pow, ← map_mul]
  change e (σ₄.toRingEquiv (g u : K) * σ₂.toRingEquiv (g u : K) ^ 2) = _
  rw [read, map_mul, map_intCast]

end SymPlGH.TwoSorted
