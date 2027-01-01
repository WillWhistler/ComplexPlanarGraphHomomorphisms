module

public import SymPlGH.Core.Finite.FiniteSUnitEquationSetup

/-!
# The qualitative height gap in a fixed number field

ESS §7 uses a lower bound for the height of every nontorsion element
of a fixed number field.  Its published quantitative bound comes from
Dobrowolski. Mathlib's Northcott theorem gives the qualitative positive gap.
-/

@[expose] public section

namespace SymPlGH
namespace UnitEquation

variable (K : Type*) [Field K] [NumberField K]

open scoped NumberField

/-- The number-field height of an `S`-unit is a finite sum of place
contributions from the archimedean places and the chosen finite set `S`.
This is the fixed-field version of ESS §7(7.2)–(7.3). -/
theorem sUnit_logHeight_eq_finite_place_sum
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (u : Kˣ) (hu : u ∈ S.unit K) :
    Height.logHeight₁ (u : K) =
      (∑ w : NumberField.InfinitePlace K,
        (w.mult : ℝ) * Real.posLog (w (u : K))) +
      ∑ w ∈ (finitePlacesOver_finite K S hS).toFinset,
        Real.posLog (w (u : K)) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro w hw
  by_contra hnot
  have hwS : w.maximalIdeal ∉ S := by
    intro hmem
    exact hnot ((finitePlacesOver_finite K S hS).mem_toFinset.mpr hmem)
  have heq := finitePlace_apply_eq_one_of_mem_sUnit K S u hu w hwS
  exact hw (by simp [heq])

/-- A nonzero number-field element has logarithmic height zero exactly
when it has finite multiplicative order. -/
theorem logHeight_eq_zero_iff_finiteOrder (x : K) (hx : x ≠ 0) :
    Height.logHeight₁ x = 0 ↔ IsOfFinOrder x := by
  constructor
  · intro hzero
    have hfinite := NumberField.finite_setOfPred_logHeight₁_le K 0
    have hpower (n : ℕ) : x ^ n ∈ {y : K | Height.logHeight₁ y ≤ 0} := by
      change Height.logHeight₁ (x ^ n) ≤ 0
      rw [Height.logHeight₁_pow, hzero]
      simp
    obtain ⟨m, n, hmn, heq⟩ :=
      hfinite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => x ^ n) hpower
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n - m, by omega, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero m hx)
    calc
      x ^ m * x ^ (n - m) = x ^ n := by rw [← pow_add]; congr 1; omega
      _ = x ^ m := heq.symm
      _ = x ^ m * 1 := (mul_one _).symm
  · intro horder
    obtain ⟨n, hn, hpow⟩ := horder.exists_pow_eq_one
    have hzero : (n : ℝ) * Height.logHeight₁ x = 0 := by
      simpa [hpow] using (Height.logHeight₁_pow x n).symm
    exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast (Nat.ne_of_gt hn))

/-- In one fixed number field, nontorsion elements have a uniform
positive logarithmic-height gap.  This is the qualitative replacement
for the quantitative Dobrowolski bound in ESS §7(d). -/
theorem exists_positive_logHeight_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : K, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ Height.logHeight₁ x := by
  let s : Set K := {x | x ≠ 0 ∧ ¬ IsOfFinOrder x}
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ :=
      Northcott.exists_min_image (Height.logHeight₁ (K := K)) s hs
    have ha' : a ≠ 0 ∧ ¬ IsOfFinOrder a := ha
    have ha0 : Height.logHeight₁ a ≠ 0 := by
      intro hz
      exact ha'.2 ((logHeight_eq_zero_iff_finiteOrder K a ha'.1).mp hz)
    refine ⟨Height.logHeight₁ a, ?_, ?_⟩
    · exact lt_of_le_of_ne (Height.zero_le_logHeight₁ a) (Ne.symm ha0)
    · intro x hx hnot
      exact hmin x ⟨hx, hnot⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx hnot
    exact False.elim (hs ⟨x, hx, hnot⟩)

private theorem sum_mul_posLog_eq_half_sum_log_abs
    {α : Type*} (s : Finset α) (c x : α → ℝ) :
    (∑ i ∈ s, c i * Real.posLog (x i)) =
      (1 / 2 : ℝ) * (∑ i ∈ s, c i * Real.log (x i)) +
        (1 / 2 : ℝ) * (∑ i ∈ s, c i * |Real.log (x i)|) := by
  calc
    (∑ i ∈ s, c i * Real.posLog (x i)) =
        ∑ i ∈ s, ((1 / 2 : ℝ) * (c i * Real.log (x i)) +
          (1 / 2 : ℝ) * (c i * |Real.log (x i)|)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← Real.half_mul_log_add_log_abs]
            ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- For an `S`-unit, height is half the weighted sum of absolute values
of its finitely supported place logarithms.  This is ESS §7(7.3).
Together with `exists_positive_logHeight_gap`, it supplies the
qualitative separation of non-torsion generator exponent vectors. -/
theorem sUnit_logHeight_eq_half_sum_abs_logs
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (u : Kˣ) (hu : u ∈ S.unit K) :
    Height.logHeight₁ (u : K) = (1 / 2 : ℝ) *
      ((∑ w : NumberField.InfinitePlace K,
          (w.mult : ℝ) * |Real.log (w (u : K))|) +
        ∑ w ∈ (finitePlacesOver_finite K S hS).toFinset,
          |Real.log (w (u : K))|) := by
  rw [sUnit_logHeight_eq_finite_place_sum K S hS u hu]
  have hbal := sUnit_localized_log_balance K S hS u hu
  let T := (finitePlacesOver_finite K S hS).toFinset
  have h1 := sum_mul_posLog_eq_half_sum_log_abs
    (Finset.univ : Finset (NumberField.InfinitePlace K))
    (fun w => (w.mult : ℝ)) (fun w => w (u : K))
  have h2 := sum_mul_posLog_eq_half_sum_log_abs T
    (fun _ => (1 : ℝ)) (fun w => w (u : K))
  simp only [one_mul] at h2
  rw [h1, h2]
  dsimp [T] at hbal ⊢
  linear_combination (1 / 2 : ℝ) * hbal

end UnitEquation
end SymPlGH
