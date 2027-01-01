module

public import SymPlGH.Hardness.Ordinary.Chart.Fusion

/-!
# Residual independence of the endpoint phases (Lemma 35.10)

See Lemma 35.10. Every character of the
group `(O, *_i)` is a row of its character table `U_i`
(`HiddenLaw.exists_row_of_character`). By endpoint fusion, for fixed
`(i, p, x)` the ratio `r(j) = α_{ij,p}(x) / α_{ij,p₀}(x)` is such a character,
equal to `U_i(a₀, ·)`; the hidden relabelling `a ↦ a + a₀` inside the
`E`-class `(i, p, x)` (`HiddenLaw.rowShift`) divides the endpoint factor by
`r` and fixes the pump.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

namespace HiddenLaw

variable (H : HiddenLaw P L X)

/-- Left multiplication in the hidden group is injective. -/
theorem mul_left_injective (i s : Fin H.h) : Function.Injective (H.mul i s) := by
  obtain ⟨k, hk⟩ := H.mul_inv i s
  have e : ∀ u, H.mul i k (H.mul i s u) = u := fun u => by
    rw [← H.mul_assoc, H.mul_comm i k s, hk, H.mul_comm i i u, H.mul_one]
  intro t t' h
  rw [← e t, h, e t']

/-- **Every character of `(O, *_i)` is a row of `U_i`.** -/
theorem exists_row_of_character (i : Fin H.h) (χ : Fin H.h → ℂ)
    (hmul : ∀ j k, χ (H.mul i j k) = χ j * χ k) (hone : χ i = 1) :
    ∃ a, ∀ t, H.U i a t = χ t := by
  by_contra hno
  push Not at hno
  have horth : ∀ a, ∑ t, χ t * star (H.U i a t) = 0 := by
    intro a
    obtain ⟨s, hs⟩ := hno a
    set S := ∑ t, χ t * star (H.U i a t)
    have hbij : Function.Bijective (H.mul i s) :=
      Finite.injective_iff_bijective.mp (H.mul_left_injective i s)
    have hS : S = χ s * star (H.U i a s) * S := by
      calc S = ∑ t, χ (H.mul i s t) * star (H.U i a (H.mul i s t)) :=
            (Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun t => χ t * star (H.U i a t))).symm
        _ = χ s * star (H.U i a s) * S := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hmul, H.U_mul, star_mul']; ring
    have hne : χ s * star (H.U i a s) ≠ 1 := by
      intro h1
      apply hs
      have u := H.u_unimod i a s
      linear_combination (-(H.U i a s)) * h1 + χ s * u
    have : S * (1 - χ s * star (H.U i a s)) = 0 := by linear_combination hS
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
  have hh : (H.h : ℂ) ≠ 0 := by exact_mod_cast (show 0 < H.h by have := H.two_le_h; omega).ne'
  have key : ∑ a, (∑ t, χ t * star (H.U i a t)) * H.U i a i = (H.h : ℂ) * χ i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ t, ∑ a, χ t * star (H.U i a t) * H.U i a i = χ t * (∑ a, star (H.U i a t) * H.U i a i) := by
      intro t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [this, H.U_col_orth]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  have h0 : (H.h : ℂ) * χ i = 0 := by
    rw [← key]; exact Finset.sum_eq_zero fun a _ => by rw [horth a, zero_mul]
  have h1 : (H.h : ℂ) = 0 := by simpa [hone] using h0
  exact hh h1

/-- Two rows of the character table that agree everywhere are equal. -/
theorem row_injective (i : Fin H.h) {a a' : Fin H.h} (h : ∀ t, H.U i a t = H.U i a' t) : a = a' := by
  by_contra hne
  have h1 := H.U_row_orth i a a'
  rw [ite_eq_right hne] at h1
  rw [Finset.sum_congr rfl fun t _ =>
    (by rw [h t, _root_.mul_comm]; exact H.u_unimod i a' t : H.U i a t * star (H.U i a' t) = 1)] at h1
  have : 0 < H.h := by have := H.two_le_h; omega
  simp at h1
  omega

end HiddenLaw

end SymPlGH.Hardness.Ordinary.Chart
