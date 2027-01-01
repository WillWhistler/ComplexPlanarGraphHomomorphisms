module

public import SymPlGH.Structure.Tools.Specialization
public import Mathlib.Analysis.Complex.Basic

/-!
# Raising the positive part of specialized entries to a power

Lemma 18.2 (multiplicative homomorphisms of the entry group). After
the prime specialization every entry is a root of unity times a positive
rational `ρ`. Multiplying each entry by `ρ^s` is the homomorphism raising
the positive part to the power `s + 1`; it and its inverse on the image are
zero-preserving specializations (`IsZeroPreservingSpecialization`), since a
monomial identity among such entries is the identity of its moduli and of its
phases. Only the moduli are used: `‖ι e_i‖ = ρ_i`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open SymPlGH.Structure.Tools
open scoped BigOperators

variable {I K : Type} [Fintype I] [Field K] [Algebra ℚ K]
variable (ι : K →+* ℂ) (e : I → K) (ρ : I → ℚ)

/-- The entries with positive part raised: `e_i ρ_i^s`. -/
def scaledEntries (s : ℕ) (i : I) : K := e i * algebraMap ℚ K (ρ i ^ s)

variable {ι e ρ}

omit [Algebra ℚ K] in
/-- The absolute value of a monomial in the entries is the monomial in the moduli. -/
theorem norm_monomial (norm : ∀ i, ‖ι (e i)‖ = (ρ i : ℝ)) (m : I → ℕ) :
    ‖ι (∏ i, e i ^ m i)‖ = ((∏ i, ρ i ^ m i : ℚ) : ℝ) := by
  rw [map_prod, norm_prod]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, norm_pow, norm]

omit [Algebra ℚ K] in
/-- If two monomials in the entries agree and the entries have moduli `ρ`, the corresponding
    monomials in `ρ` agree. -/
theorem moduli_eq (norm : ∀ i, ‖ι (e i)‖ = (ρ i : ℝ)) {m n : I → ℕ}
    (h : ∏ i, e i ^ m i = ∏ i, e i ^ n i) : ∏ i, ρ i ^ m i = ∏ i, ρ i ^ n i := by
  have := congrArg (fun z => ‖ι z‖) h
  simp only [norm_monomial norm] at this
  exact_mod_cast this

/-- A monomial in the scaled entries is the monomial in the entries times the `s`-th power of the
    monomial in `ρ`. -/
theorem prod_scaled (s : ℕ) (m : I → ℕ) :
    ∏ i, scaledEntries e ρ s i ^ m i =
      (∏ i, e i ^ m i) * algebraMap ℚ K ((∏ i, ρ i ^ m i) ^ s) := by
  unfold scaledEntries
  simp only [mul_pow, Finset.prod_mul_distrib, map_pow, map_prod]
  congr 1
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Raising the positive part is a zero-preserving specialization. -/
theorem specialization_scaled (norm : ∀ i, ‖ι (e i)‖ = (ρ i : ℝ)) (s : ℕ) :
    IsZeroPreservingSpecialization e (scaledEntries e ρ s) := by
  refine ⟨fun i h => by simp [scaledEntries, h], fun m n _ same => ?_⟩
  rw [prod_scaled, prod_scaled, same, moduli_eq norm same]

/-- Its inverse on the image is one as well. -/
theorem specialization_unscaled (norm : ∀ i, ‖ι (e i)‖ = (ρ i : ℝ)) (pos : ∀ i, 0 < ρ i)
    (s : ℕ) : IsZeroPreservingSpecialization (scaledEntries e ρ s) e := by
  have normScaled : ∀ i, ‖ι (scaledEntries e ρ s i)‖ = ((ρ i ^ (s + 1) : ℚ) : ℝ) := by
    intro i
    unfold scaledEntries
    rw [map_mul, norm_mul, norm, show ι (algebraMap ℚ K (ρ i ^ s)) = ((ρ i ^ s : ℚ) : ℂ) from
      eq_ratCast (ι.comp (algebraMap ℚ K)) _]
    have : ((ρ i ^ s : ℚ) : ℂ) = (((ρ i ^ s : ℚ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := pos i; exact_mod_cast (pow_pos this s).le)]
    push_cast
    ring
  refine ⟨fun i h => ?_, fun m n hne same => ?_⟩
  · unfold scaledEntries at h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h ((map_ne_zero _).mpr (pow_ne_zero _ (pos i).ne'))
  · have mod := moduli_eq normScaled same
    have mod' : ∏ i, ρ i ^ m i = ∏ i, ρ i ^ n i := by
      have pm : 0 ≤ ∏ i, ρ i ^ m i := Finset.prod_nonneg fun i _ => by have := pos i; positivity
      have pn : 0 ≤ ∏ i, ρ i ^ n i := Finset.prod_nonneg fun i _ => by have := pos i; positivity
      refine (pow_left_inj₀ pm pn (Nat.succ_ne_zero s)).mp ?_
      simpa only [← pow_mul, ← Finset.prod_pow, mul_comm] using mod
    have nz : algebraMap ℚ K ((∏ i, ρ i ^ m i) ^ s) ≠ 0 := by
      rw [map_ne_zero]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (pos i).ne')
    rw [prod_scaled, prod_scaled, mod'] at same
    exact mul_right_cancel₀ (by rwa [mod'] at nz) same

end SymPlGH.Structure

end
