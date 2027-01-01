module

public import SymPlGH.Problem.NormalizedProportionalQuotient

/-!
# Weighted pairings on a selected row support

The weights are strictly positive on the selected support. Equality
in Cauchy–Schwarz detects the actual proportionality relation of
columns restricted to those rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I : Type*}

/-- The columns restricted to the selected row support, as rows of
the matrix used to form the proportional quotient. -/
def selectedSupportColumns (M : Matrix I I ℂ) (T : Finset I) : Matrix I T ℂ :=
  fun y x => M x.val y

/-- The Hermitian pairing with the positive weights on the selected
row support. -/
def weightedSupportPairing (M : Matrix I I ℂ) (T : Finset I) (w : T → ℝ) (y z : I) : ℂ :=
  ∑ x : T, ((w x : ℝ) : ℂ) * (M x.val y * star (M x.val z))

/-- A weighted pairing has magnitude equal to the total mass exactly
when the selected columns are proportional. -/
theorem weightedSupportPairing_norm_eq_mass_iff
    (M : Matrix I I ℂ) (T : Finset I) [Nonempty T] (w : T → ℝ)
    (positive : ∀ x, 0 < w x) (unit : ∀ (x : T) y, ‖M x.val y‖ = 1)
    (y z : I) :
    ‖weightedSupportPairing M T w y z‖ = ∑ x : T, w x ↔
      FlatRowsProportional (selectedSupportColumns M T) y z := by
  let K : ℝ := ∑ x : T, w x
  have hK : 0 < K := Finset.sum_pos (fun x _ => positive x) Finset.univ_nonempty
  let s (x : T) : ℂ := (Real.sqrt (w x) : ℂ)
  let A : Matrix I T ℂ := fun i x => s x * M x.val i
  have hs (x : T) : s x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (positive x)).ne'
  have live (j : I) : ∃ x : T, A j x ≠ 0 := by
    obtain ⟨x⟩ := ‹Nonempty T›
    exact ⟨x, mul_ne_zero (hs x) (norm_ne_zero_iff.mp ((unit x j).trans_ne one_ne_zero))⟩
  have weight (i : I) (x : T) : ‖A i x‖ ^ 2 = w x := by
    change ‖(Real.sqrt (w x) : ℂ) * M x.val i‖ ^ 2 = _
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), unit, mul_one, Real.sq_sqrt (positive x).le]
  have gram (i j : I) : ∑ x : T, A i x * star (A j x) = weightedSupportPairing M T w i j := by
    unfold weightedSupportPairing
    apply Finset.sum_congr rfl
    intro x _
    have real : star (s x) = s x := by simp [s]
    have square : s x * s x = (w x : ℂ) := by
      rw [← pow_two]
      change (Real.sqrt (w x) : ℂ) ^ 2 = _
      rw [← Complex.ofReal_pow, Real.sq_sqrt (positive x).le]
    change (s x * M x.val i) * star (s x * M x.val j) = _
    rw [star_mul, real, ← square]
    ring
  have asRatio :
      SymPlGH.finiteComplexNormalizedGram A y z =
        ‖weightedSupportPairing M T w y z‖ ^ 2 / (K * K) := by
    rw [SymPlGH.finiteComplexNormalizedGram_formula A, gram]
    simp only [weight, K]
  have equalNorm :
      ‖weightedSupportPairing M T w y z‖ = K ↔
        SymPlGH.finiteComplexNormalizedGram A y z = 1 := by
    rw [asRatio, div_eq_iff (mul_ne_zero hK.ne' hK.ne'), one_mul, ← pow_two]
    exact (sq_eq_sq₀ (norm_nonneg _) hK.le).symm
  rw [equalNorm, SymPlGH.finiteComplexNormalizedGram_eq_one_iff A y z (live y) (live z)]
  rw [show FlatRowsProportional (selectedSupportColumns M T) y z ↔
      FlatRowsProportional (selectedSupportColumns M T) z y from
    ⟨(proportionalRowsSetoid (selectedSupportColumns M T)).symm,
      (proportionalRowsSetoid (selectedSupportColumns M T)).symm⟩]
  constructor
  · rintro ⟨c, hc, same⟩
    refine ⟨c, hc, fun x => mul_left_cancel₀ (hs x) ?_⟩
    change s x * M x.val z = s x * (c * M x.val y)
    calc
      _ = c * (s x * M x.val y) := same x
      _ = _ := by ring
  · rintro ⟨c, hc, same⟩
    refine ⟨c, hc, fun x => ?_⟩
    change s x * M x.val z = c * (s x * M x.val y)
    have h : M x.val z = c * M x.val y := same x
    rw [h]
    ring

/-- Different actual proportional classes have zero weighted pairing
when every nonzero pairing has the full mass as its modulus. -/
theorem weightedSupportPairing_eq_zero_of_different
    (M : Matrix I I ℂ) (T : Finset I) [Nonempty T] (w : T → ℝ)
    (positive : ∀ x, 0 < w x) (unit : ∀ (x : T) y, ‖M x.val y‖ = 1)
    (saturated : ∀ y z, weightedSupportPairing M T w y z ≠ 0 →
      ‖weightedSupportPairing M T w y z‖ = ∑ x : T, w x)
    {y z : I} (different : ¬ FlatRowsProportional (selectedSupportColumns M T) y z) :
    weightedSupportPairing M T w y z = 0 := by
  by_contra live
  exact different ((weightedSupportPairing_norm_eq_mass_iff M T w positive unit y z).mp
    (saturated y z live))

end SymPlGH.TwoSorted
