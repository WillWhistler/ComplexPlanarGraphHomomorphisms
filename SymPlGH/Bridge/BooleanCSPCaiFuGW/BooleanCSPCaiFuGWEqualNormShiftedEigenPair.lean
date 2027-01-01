module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWTransitionNormPowerObstruction
public import PlanarHom.PowerRootLiftMatrix

/-!
# Equal-norm eigenvalue pairs under a common shift

The algebraic part of Kowalczyk Chapter 5, Lemma 53 and Corollary 6:
two distinct equal-norm complex roots which remain equal-norm after
the same nonzero shift become a conjugate pair upon dividing by the
shift. The trace and determinant readouts below retain the exact
matrix characteristic-root laws as visible hypotheses.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

/-- Equality of moduli is equality of complex squared norms. -/
theorem complex_mul_conj_eq_of_norm_eq
    {a b : ℂ} (h : ‖a‖ = ‖b‖) :
    a * star a = b * star b := by
  calc
    a * star a = (‖a‖ ^ 2 : ℂ) := by
      simpa only [starRingEnd_apply] using Complex.mul_conj' a
    _ = (‖b‖ ^ 2 : ℂ) := by rw [h]
    _ = b * star b := by
      simpa only [starRingEnd_apply] using (Complex.mul_conj' b).symm

/-- Equal norms before and after adding one force a distinct pair to
be complex conjugates. The proof uses only the two squared-norm
equations and cancellation of the nonzero difference. -/
theorem complex_conj_of_equalNorm_and_shiftOne
    {a b : ℂ} (hne : a ≠ b)
    (hnorm : ‖a‖ = ‖b‖)
    (hshift : ‖a + 1‖ = ‖b + 1‖) :
    star a = b := by
  have hab := complex_mul_conj_eq_of_norm_eq hnorm
  have hshiftAB := complex_mul_conj_eq_of_norm_eq hshift
  have hsum : a + star a = b + star b := by
    calc
      a + star a =
          (a + 1) * star (a + 1) -
            a * star a - 1 := by simp [star_add]; ring
      _ = (b + 1) * star (b + 1) -
            b * star b - 1 := by rw [hshiftAB, hab]
      _ = b + star b := by simp [star_add]; ring
  have hfactor : (a - b) * (star a - b) = 0 := by
    calc
      (a - b) * (star a - b) =
          (a * star a - b * star b) -
            b * ((a + star a) -
              (b + star b)) := by ring
      _ = 0 := by rw [hab, hsum]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left
    (sub_ne_zero.mpr hne))

/-- The exact shifted-pair normalization used in the recursive case
split. Neither root nor shifted root is required to be nonzero. -/
theorem complex_normalized_conj_of_equalNorm_shift
    {a b delta : ℂ} (hab : a ≠ b) (hdelta : delta ≠ 0)
    (hnorm : ‖a‖ = ‖b‖)
    (hshift : ‖a + delta‖ = ‖b + delta‖) :
    star (a / delta) = b / delta := by
  have hne : a / delta ≠ b / delta := by
    intro h
    exact hab ((div_left_inj₀ hdelta).mp h)
  have hnormDiv : ‖a / delta‖ = ‖b / delta‖ := by
    rw [norm_div, norm_div, hnorm]
  have hshiftDiv : ‖a / delta + 1‖ = ‖b / delta + 1‖ := by
    have ha : a / delta + 1 = (a + delta) / delta := by
      calc
        a / delta + 1 = a / delta + delta / delta := by rw [div_self hdelta]
        _ = (a + delta) / delta := (add_div a delta delta).symm
    have hb : b / delta + 1 = (b + delta) / delta := by
      calc
        b / delta + 1 = b / delta + delta / delta := by rw [div_self hdelta]
        _ = (b + delta) / delta := (add_div b delta delta).symm
    rw [ha, hb, norm_div, norm_div, hshift]
  exact complex_conj_of_equalNorm_and_shiftOne hne hnormDiv hshiftDiv

/-- The normalized trace of the shifted pair lies on the real axis. -/
theorem complex_equalNorm_shift_trace_div_im_zero
    {a b delta : ℂ} (hab : a ≠ b) (hdelta : delta ≠ 0)
    (hnorm : ‖a‖ = ‖b‖)
    (hshift : ‖a + delta‖ = ‖b + delta‖) :
    ((a + b) / delta).im = 0 := by
  have hconj := complex_normalized_conj_of_equalNorm_shift
    hab hdelta hnorm hshift
  have hstarIm : (star (a / delta)).im = -(a / delta).im := by
    simpa only [starRingEnd_apply] using Complex.conj_im (a / delta)
  calc
    ((a + b) / delta).im = (a / delta + b / delta).im := by rw [add_div]
    _ = (a / delta + star (a / delta)).im := by rw [hconj]
    _ = 0 := by rw [Complex.add_im, hstarIm]; ring

/-- The normalized determinant of the shifted pair also lies on
the real axis. -/
theorem complex_equalNorm_shift_det_div_im_zero
    {a b delta : ℂ} (hab : a ≠ b) (hdelta : delta ≠ 0)
    (hnorm : ‖a‖ = ‖b‖)
    (hshift : ‖a + delta‖ = ‖b + delta‖) :
    ((a * b) / delta ^ 2).im = 0 := by
  have hconj := complex_normalized_conj_of_equalNorm_shift
    hab hdelta hnorm hshift
  have hquot : (a * b) / delta ^ 2 = (a / delta) * (b / delta) := by
    rw [pow_two, mul_div_mul_comm]
  have hnormSq : (a / delta) * star (a / delta) =
      (‖a / delta‖ ^ 2 : ℂ) := by
    simpa only [starRingEnd_apply] using Complex.mul_conj' (a / delta)
  rw [hquot, ← hconj, hnormSq]
  rw [← Complex.ofReal_pow]
  exact Complex.ofReal_im _

/-- Matrix form with the exact trace and determinant root laws visible.
Those laws can be supplied by a two-root characteristic-polynomial
calculation for a concrete transition. -/
theorem binaryTransition_equalNorm_shift_trace_det_real
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (a b delta : ℂ) (hab : a ≠ b) (hdelta : delta ≠ 0)
    (hnorm : ‖a‖ = ‖b‖)
    (hshift : ‖a + delta‖ = ‖b + delta‖)
    (htrace : M.trace = a + b)
    (hdet : M.det = a * b) :
    (M.trace / delta).im = 0 ∧
      (M.det / delta ^ 2).im = 0 := by
  rw [htrace, hdet]
  exact ⟨complex_equalNorm_shift_trace_div_im_zero hab hdelta hnorm hshift,
    complex_equalNorm_shift_det_div_im_zero hab hdelta hnorm hshift⟩

end SymPlGH.Bridge
