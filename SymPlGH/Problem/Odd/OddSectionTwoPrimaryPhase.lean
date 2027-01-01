module

public import SymPlGH.Problem.Flat.FlatPowerSums
public import SymPlGH.Problem.WeightedHadamardRootRatios
public import SymPlGH.Literature.LamLeungPrimePower

/-!
# Two-primary phases on odd field sections

A saturated autocorrelation on a coset of an odd group has
constant two-primary phase. The odd length makes each correlation
nonzero. Saturation then turns translation into multiplication by
a single two-primary root, and the odd translation order cancels it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators

variable {G : Type} [Group G] [Fintype G]

/-- The two-primary part is constant on an odd-order group when
its autocorrelations have either zero norm or the full norm. -/
theorem twoPrimaryPhase_eq_of_oddAutocorrelations (odd : Odd (Fintype.card G))
    (power : ℕ) (w : G → ℂ) (roots : ∀ a, w a ^ (2 ^ power : ℕ) = 1)
    (saturated : ∀ h, let sum := ∑ a, w a * star (w (a * h))
      sum ≠ 0 → ‖sum‖ = Fintype.card G) :
    ∀ a b, w a = w b := by
  have positive : 0 < (2 : ℕ)^power := pow_pos Nat.zero_lt_two _
  have unit (a : G) : ‖w a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (roots a) positive.ne'
  have nonzero (a : G) : w a ≠ 0 := fun null => by
    have u := unit a
    rw [null,norm_zero] at u
    exact zero_ne_one u
  have fixed (h : G) : ∀ a, w (a * h) = w a := by
    let term (a : G) := w a * star (w (a * h))
    have termRoot (a : G) : term a ^ (2^power : ℕ) = 1 := by
      simp only [term,mul_pow,← star_pow,roots,star_one,mul_one]
    let number : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
    have correlation : (∑ a, term a) ≠ 0 := by
      intro zero
      exact SymPlGH.LamLeung.twoPower_sum_ne_zero_of_odd power odd (term ∘ number)
        (fun i => termRoot (number i)) ((number.sum_comp term).trans zero)
    have equal (a : G) : term a = term 1 :=
      SymPlGH.eq_of_norm_sum_eq_card term
        (fun a => Complex.norm_eq_one_of_pow_eq_one (termRoot a) positive.ne') (saturated h correlation) a 1
    let phase := star (term 1)
    have phaseRoot : phase ^ (2^power : ℕ) = 1 := by
      simp only [phase,← star_pow,termRoot,star_one]
    have step (a : G) : w (a * h) = phase * w a := by
      have normOne : w a * star (w a) = 1 := by
        rw [Complex.star_def,Complex.mul_conj',unit a]
        norm_num
      calc
        _ = (w a * star (w a)) * w (a * h) := by rw [normOne,one_mul]
        _ = star (term a) * w a := by simp only [term,star_mul,star_star]; ac_rfl
        _ = _ := by rw [equal a]
    have iterate (n : ℕ) (a : G) : w (a * h^n) = phase^n * w a := by
      induction n with
      | zero => simp
      | succ n prev =>
        rw [pow_succ h,← mul_assoc,step,prev,pow_succ',mul_assoc]
    have closed := iterate (orderOf h) 1
    rw [pow_orderOf_eq_one,mul_one] at closed
    have phaseOrder : phase ^ orderOf h = 1 :=
      mul_right_cancel₀ (nonzero (1 : G)) (closed.symm.trans (one_mul _).symm)
    have hOdd : Odd (orderOf h) := odd.of_dvd_nat orderOf_dvd_card
    have coprime : (orderOf h).Coprime (2^power) := (Nat.coprime_two_right.mpr hOdd).pow_right _
    have one : phase = 1 := eq_of_coprime_powers_on_roots positive coprime phaseRoot (one_pow _)
      (phaseOrder.trans (one_pow _).symm)
    intro a
    rw [step,one,one_mul]
  intro a b
  simpa only [mul_inv_cancel_left] using (fixed (a⁻¹ * b) a).symm

omit [Fintype G] in
/-- In a supported field section the coset coordinates inherit
the same constancy for the two-primary part. -/
theorem twoPrimaryPhase_eq_on_oddCoset (H : Subgroup G) [Fintype H] (odd : Odd (Fintype.card H))
    (base : G) (power : ℕ) (w : G → ℂ)
    (roots : ∀ a : H, w (base * a.val) ^ (2^power : ℕ) = 1)
    (saturated : ∀ h : H, let sum := ∑ a : H, w (base * a.val) * star (w (base * (a*h).val))
      sum ≠ 0 → ‖sum‖ = Fintype.card H) :
    ∀ a b : G, base⁻¹ * a ∈ H → base⁻¹ * b ∈ H → w a = w b := by
  intro a b left right
  have phase := twoPrimaryPhase_eq_of_oddAutocorrelations odd power (fun h : H => w (base * h.val))
    roots saturated (⟨base⁻¹ * a,left⟩ : H) ⟨base⁻¹ * b,right⟩
  simpa only [mul_inv_cancel_left] using phase

end SymPlGH.TwoSorted
