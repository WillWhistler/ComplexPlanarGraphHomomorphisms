module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWKowalczykDegreeFourSyzygy

/-!
# Loop spectra when a trace or determinant factor vanishes

These are the exceptional algebraic cases of Kowalczyk's Lemma 62
at equality degree four. The two individual loop transfers and
their product are retained in their exact order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

private theorem complex_eq_own_real (z : ℂ) (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simpa using h)

private theorem reciprocal_im_ne_zero (z : ℂ) (nonreal : z.im ≠ 0) : z⁻¹.im ≠ 0 := by
  intro realInverse
  have nz : z ≠ 0 := fun equal => nonreal (by simp [equal])
  have inverse := complex_eq_own_real z⁻¹ realInverse
  have product : z * (((z⁻¹).re : ℝ) : ℂ) = 1 := inverse ▸ mul_inv_cancel₀ nz
  have imag := congrArg Complex.im product
  have zero : z.im * (z⁻¹).re = 0 := by simpa [Complex.mul_im] using imag
  have invRealZero : (z⁻¹).re = 0 := (mul_eq_zero.mp zero).resolve_left nonreal
  simp [invRealZero] at product

private theorem affine_reciprocal_im_ne_zero (z : ℂ) (c d : ℝ)
    (nonreal : z.im ≠ 0) (dNonzero : d ≠ 0) :
    ((c : ℂ) + (d : ℂ) * z⁻¹).im ≠ 0 := by
  simpa [Complex.add_im, Complex.mul_im] using
    mul_ne_zero dNonzero (reciprocal_im_ne_zero z nonreal)

variable (a b : ℂ)

abbrev BooleanCSPCaiFuGWFourLoopSpectrum.X := kowalczykDegreeFourX a b
open BooleanCSPCaiFuGWFourLoopSpectrum
abbrev BooleanCSPCaiFuGWFourLoopSpectrum.Y := kowalczykDegreeFourY a b
abbrev BooleanCSPCaiFuGWFourLoopSpectrum.T5 := Y a b + 2 * X a b ^ 2
abbrev T6 := Y a b + 2 * X a b
abbrev BooleanCSPCaiFuGWFourLoopSpectrum.U := Y a b + X a b + X a b ^ 3
abbrev BooleanCSPCaiFuGWFourLoopSpectrum.V := Y a b + 2 * X a b - X a b ^ 2 + 1
abbrev M5 := kowalczykDegreeFourM40 a b
abbrev M6 := kowalczykDegreeFourM22 a b
abbrev M7 := kowalczykDegreeFourLoopProduct a b

private theorem determinant5 :
    (M5 a b).det = X a b * (X a b - 1) * T5 a b := by
  rw [kowalczykDegreeFour_M40_det]
  ring

private theorem determinant6 :
    (M6 a b).det = (X a b - 1) * U a b := by
  rw [kowalczykDegreeFour_M22_det]
  ring

private theorem determinant7 :
    (M7 a b).det = (M5 a b).det * (M6 a b).det := Matrix.det_mul _ _

private theorem trace5 : (M5 a b).trace = T5 a b := by
  exact kowalczykDegreeFour_M40_trace a b

private theorem trace6 : (M6 a b).trace = T6 a b := by
  exact kowalczykDegreeFour_M22_trace a b

abbrev SpectrumAlternatives :=
  BinaryComplexNonsingularUnequalNormSpectrum (M5 a b) ∨
  BinaryComplexNonsingularUnequalNormSpectrum (M6 a b) ∨
  BinaryComplexNonsingularUnequalNormSpectrum (M7 a b)

private theorem ratio5 (hx : X a b ≠ 0) (hone : X a b ≠ 1) (ht : T5 a b ≠ 0) :
    (M5 a b).trace ^ 2 / (M5 a b).det = T5 a b / (X a b * (X a b - 1)) := by
  rw [trace5, determinant5]
  field_simp [hx, sub_ne_zero.mpr hone, ht]

private theorem spectrum5_of_ratio (hx : X a b ≠ 0) (hone : X a b ≠ 1) (ht : T5 a b ≠ 0)
    (nonreal : (T5 a b / (X a b * (X a b - 1))).im ≠ 0) :
    SpectrumAlternatives a b := by
  apply Or.inl
  apply complexBinarySpectrum_of_traceRatio _ (by
    rw [determinant5]
    exact mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hone)) ht)
  exact Or.inl (by rw [ratio5 a b hx hone ht]; exact nonreal)

/-- If (X=-1), the first loop trace ratio already detects the
nonreal value of (Y). -/
theorem kowalczykDegreeFour_loopSpectrum_of_X_neg_one
    (hx : X a b = -1) (hy : (Y a b).im ≠ 0) : SpectrumAlternatives a b := by
  have ht : T5 a b ≠ 0 := by
    intro zero
    have im := congrArg Complex.im zero
    exact hy (by simpa [T5, hx, Complex.add_im] using im)
  apply spectrum5_of_ratio a b (by rw [hx]; norm_num) (by rw [hx]; norm_num) ht
  rw [show T5 a b / (X a b * (X a b - 1)) = (Y a b + 2) * ((1 / 2 : ℝ) : ℂ) by
    simp [T5, hx]
    ring]
  simp [Complex.mul_im, Complex.add_im, hy]

/-- Lemma 62 when (Y+2X^2=0). The second loop ratio becomes
(4+4/(X-1)). -/
theorem kowalczykDegreeFour_loopSpectrum_of_trace5_zero
    (hx : X a b ≠ 0) (hone : X a b ≠ 1)
    (nonreal : (X a b).im ≠ 0 ∨ (Y a b).im ≠ 0) (ht : T5 a b = 0) :
    SpectrumAlternatives a b := by
  let x := X a b
  let y := Y a b
  have yEq : y = -2 * x ^ 2 := by
    change y + 2 * x ^ 2 = 0 at ht
    linear_combination ht
  have xNonreal : x.im ≠ 0 := fun h =>
    nonreal.elim (fun neq => neq h) (fun neq => neq (by
      change y.im = 0
      rw [yEq]
      simp [pow_two, Complex.mul_im, h]))
  have det6 : (M6 a b).det = x * (x - 1) ^ 3 := by
    rw [determinant6]
    change (x - 1) * (y + x + x ^ 3) = _
    rw [yEq]
    ring
  have t6 : (M6 a b).trace = -2 * x * (x - 1) := by
    rw [trace6]
    change y + 2 * x = _
    rw [yEq]
    ring
  have d : x - 1 ≠ 0 := sub_ne_zero.mpr hone
  have hx' : x ≠ 0 := hx
  have nonzero : (M6 a b).det ≠ 0 := by rw [det6]; exact mul_ne_zero hx (pow_ne_zero _ d)
  apply Or.inr ∘ Or.inl
  apply complexBinarySpectrum_of_traceRatio _ nonzero
  left
  rw [t6, det6,
    show (-2 * x * (x - 1)) ^ 2 / (x * (x - 1) ^ 3) = 4 + 4 * (x - 1)⁻¹ by
      calc
        _ = (4 * x) / (x - 1) := by
          apply (div_eq_div_iff (mul_ne_zero hx' (pow_ne_zero _ d)) d).mpr
          ring
        _ = _ := by
          rw [div_eq_mul_inv]
          have cancel := mul_inv_cancel₀ d
          linear_combination 4 * cancel]
  exact affine_reciprocal_im_ne_zero (x - 1) 4 4 (by simpa [Complex.sub_im] using xNonreal) (by norm_num)

/-- If the second loop trace vanishes, the product has ratio
(2+2/X). -/
theorem kowalczykDegreeFour_loopSpectrum_of_trace6_zero
    (hx : X a b ≠ 0) (hone : X a b ≠ 1)
    (nonreal : (X a b).im ≠ 0 ∨ (Y a b).im ≠ 0) (ht : T6 a b = 0) :
    SpectrumAlternatives a b := by
  let x := X a b
  let y := Y a b
  have yEq : y = -2 * x := by
    change y + 2 * x = 0 at ht
    linear_combination ht
  have xNonreal : x.im ≠ 0 := fun h =>
    nonreal.elim (fun neq => neq h) (fun neq => neq (by
      change y.im = 0
      rw [yEq]
      simp [Complex.mul_im, h]))
  have hx' : x ≠ 0 := hx
  have minus : x - 1 ≠ 0 := sub_ne_zero.mpr hone
  have plus : x + 1 ≠ 0 := by
    intro zero
    apply xNonreal
    simpa [Complex.add_im] using congrArg Complex.im zero
  have det7 : (M7 a b).det = 2 * x ^ 3 * (x - 1) ^ 4 * (x + 1) := by
    rw [kowalczykDegreeFour_loopProduct_det]
    change (x - 1) ^ 2 * x * (y + 2 * x ^ 2) * (y + x + x ^ 3) = _
    rw [yEq]
    ring
  have tr7 : (M7 a b).trace = -2 * x * (x - 1) ^ 2 * (x + 1) := by
    rw [kowalczykDegreeFour_loopProduct_trace]
    change (y + 2 * x ^ 2) * (y + 2 * x - x ^ 2 + 1) = _
    rw [yEq]
    ring
  have detValueNonzero : 2 * x ^ 3 * (x - 1) ^ 4 * (x + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx'))
      (pow_ne_zero _ minus)) plus
  have detNonzero : (M7 a b).det ≠ 0 := det7 ▸ detValueNonzero
  apply Or.inr ∘ Or.inr
  apply complexBinarySpectrum_of_traceRatio _ detNonzero
  left
  have ratio : (-2 * x * (x - 1) ^ 2 * (x + 1)) ^ 2 /
      (2 * x ^ 3 * (x - 1) ^ 4 * (x + 1)) = 2 + 2 * x⁻¹ := by
    calc
      _ = (2 * (x + 1)) / x := by
        apply (div_eq_div_iff detValueNonzero hx').mpr
        ring
      _ = _ := by
        rw [div_eq_mul_inv]
        linear_combination 2 * mul_inv_cancel₀ hx'
  rw [tr7, det7, ratio]
  exact affine_reciprocal_im_ne_zero x 2 2 xNonreal (by norm_num)

/-- When the second loop determinant factor vanishes, the first
trace ratio is (1-X). -/
theorem kowalczykDegreeFour_loopSpectrum_of_det6_factor_zero
    (hx : X a b ≠ 0) (hone : X a b ≠ 1)
    (nonreal : (X a b).im ≠ 0 ∨ (Y a b).im ≠ 0) (hu : U a b = 0) :
    SpectrumAlternatives a b := by
  let x := X a b
  let y := Y a b
  have yEq : y = -x - x ^ 3 := by
    change y + x + x ^ 3 = 0 at hu
    linear_combination hu
  have xNonreal : x.im ≠ 0 := fun h =>
    nonreal.elim (fun neq => neq h) (fun neq => neq (by
      change y.im = 0
      rw [yEq]
      simp [pow_succ, Complex.mul_im, Complex.sub_im, h]))
  have d : x - 1 ≠ 0 := sub_ne_zero.mpr hone
  have hx' : x ≠ 0 := hx
  have factor : T5 a b = -x * (x - 1) ^ 2 := by
    change y + 2 * x ^ 2 = _
    rw [yEq]
    ring
  have ht : T5 a b ≠ 0 := by
    rw [factor]
    exact mul_ne_zero (neg_ne_zero.mpr hx') (pow_ne_zero _ d)
  apply spectrum5_of_ratio a b hx hone ht
  rw [factor]
  change ((-x * (x - 1) ^ 2) / (x * (x - 1))).im ≠ 0
  rw [show (-x * (x - 1) ^ 2) / (x * (x - 1)) = 1 - x by
    apply (div_eq_iff (mul_ne_zero hx' d)).mpr
    ring]
  simpa [Complex.sub_im] using xNonreal

/-- When the second trace factor of the product vanishes, the first
trace ratio is (3+1/X). -/
theorem kowalczykDegreeFour_loopSpectrum_of_trace7_factor_zero
    (hx : X a b ≠ 0) (hone : X a b ≠ 1)
    (nonreal : (X a b).im ≠ 0 ∨ (Y a b).im ≠ 0) (hv : V a b = 0) :
    SpectrumAlternatives a b := by
  let x := X a b
  let y := Y a b
  have yEq : y = x ^ 2 - 2 * x - 1 := by
    change y + 2 * x - x ^ 2 + 1 = 0 at hv
    linear_combination hv
  have xNonreal : x.im ≠ 0 := fun h =>
    nonreal.elim (fun neq => neq h) (fun neq => neq (by
      change y.im = 0
      rw [yEq]
      simp [pow_two, Complex.mul_im, Complex.sub_im, h]))
  have hx' : x ≠ 0 := hx
  have d : x - 1 ≠ 0 := sub_ne_zero.mpr hone
  have threeX : 3 * x + 1 ≠ 0 := by
    intro zero
    apply xNonreal
    have imag := congrArg Complex.im zero
    norm_num [Complex.add_im, Complex.mul_im] at imag
    linarith
  have factor : T5 a b = (x - 1) * (3 * x + 1) := by
    change y + 2 * x ^ 2 = _
    rw [yEq]
    ring
  have ht : T5 a b ≠ 0 := by
    rw [factor]
    exact mul_ne_zero d threeX
  apply spectrum5_of_ratio a b hx hone ht
  rw [factor]
  change (((x - 1) * (3 * x + 1)) / (x * (x - 1))).im ≠ 0
  rw [show ((x - 1) * (3 * x + 1)) / (x * (x - 1)) = 3 + x⁻¹ by
    calc
      _ = (3 * x + 1) / x := by
        apply (div_eq_div_iff (mul_ne_zero hx' d) hx').mpr
        ring
      _ = _ := by
        rw [div_eq_mul_inv]
        linear_combination 3 * mul_inv_cancel₀ hx']
  simpa using affine_reciprocal_im_ne_zero x 3 1 xNonreal (by norm_num)

private theorem positive_re (z : ℂ) (real : z.im = 0) (nonnegative : 0 ≤ z.re)
    (nonzero : z ≠ 0) : 0 < z.re :=
  lt_of_le_of_ne nonnegative (fun h => nonzero (Complex.ext (by simpa using h.symm) (by simpa using real)))

private theorem square_positive_real_im_zero (z : ℂ) (realSquare : (z ^ 2).im = 0)
    (positive : 0 < (z ^ 2).re) : z.im = 0 := by
  by_contra nonreal
  have product : z.re * z.im = 0 := by
    rw [pow_two, Complex.mul_im] at realSquare
    linarith
  have realZero : z.re = 0 := (mul_eq_zero.mp product).resolve_right nonreal
  rw [pow_two, Complex.mul_re, realZero] at positive
  nlinarith [sq_nonneg z.im]

set_option maxHeartbeats 400000 in
private theorem loopSpectrum_of_nonzero_factors
    (hx : X a b ≠ 0) (hone : X a b ≠ 1) (hnegative : X a b ≠ -1)
    (nonreal : (X a b).im ≠ 0 ∨ (Y a b).im ≠ 0)
    (ht5 : T5 a b ≠ 0) (ht6 : T6 a b ≠ 0) (hu : U a b ≠ 0) (hv : V a b ≠ 0) :
    SpectrumAlternatives a b := by
  let x := X a b
  let y := Y a b
  have dx : x - 1 ≠ 0 := sub_ne_zero.mpr hone
  have d5 : (M5 a b).det ≠ 0 := by rw [determinant5]; exact mul_ne_zero (mul_ne_zero hx dx) ht5
  have d6 : (M6 a b).det ≠ 0 := by rw [determinant6]; exact mul_ne_zero dx hu
  have d7 : (M7 a b).det ≠ 0 := by rw [determinant7]; exact mul_ne_zero d5 d6
  have ht7 : (M7 a b).trace ≠ 0 := by
    rw [kowalczykDegreeFour_loopProduct_trace]
    exact mul_ne_zero ht5 hv
  by_contra impossible
  let r5 := (M5 a b).trace ^ 2 / (M5 a b).det
  let r6 := (M6 a b).trace ^ 2 / (M6 a b).det
  let r7 := (M7 a b).trace ^ 2 / (M7 a b).det
  have nz5 : r5 ≠ 0 := div_ne_zero (pow_ne_zero _ (trace5 a b ▸ ht5)) d5
  have nz6 : r6 ≠ 0 := div_ne_zero (pow_ne_zero _ (trace6 a b ▸ ht6)) d6
  have nz7 : r7 ≠ 0 := div_ne_zero (pow_ne_zero _ ht7) d7
  obtain ⟨real5, nonnegative5⟩ := complexBinaryTraceRatio_nonnegative_of_noUnequalNorm (M5 a b) d5
    (fun h => impossible (Or.inl h))
  obtain ⟨real6, nonnegative6⟩ := complexBinaryTraceRatio_nonnegative_of_noUnequalNorm (M6 a b) d6
    (fun h => impossible (Or.inr (Or.inl h)))
  obtain ⟨real7, nonnegative7⟩ := complexBinaryTraceRatio_nonnegative_of_noUnequalNorm (M7 a b) d7
    (fun h => impossible (Or.inr (Or.inr h)))
  replace real5 : r5.im = 0 := real5
  replace nonnegative5 : 0 ≤ r5.re := nonnegative5
  replace real6 : r6.im = 0 := real6
  replace nonnegative6 : 0 ≤ r6.re := nonnegative6
  replace real7 : r7.im = 0 := real7
  replace nonnegative7 : 0 ≤ r7.re := nonnegative7
  have square : r7 / (r5 * r6) = (V a b / T6 a b) ^ 2 := by
    simp only [r5, r6, r7, trace5, trace6, determinant7, kowalczykDegreeFour_loopProduct_trace]
    field_simp [d5, d6, ht5, ht6]
  have quotient : r7 / (r5 * r6) = ((r7.re / (r5.re * r6.re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    exact congrArg₂ (fun u v : ℂ => u / v) (complex_eq_own_real r7 real7)
      (congrArg₂ (fun u v : ℂ => u * v) (complex_eq_own_real r5 real5) (complex_eq_own_real r6 real6))
  have vReal : (V a b / T6 a b).im = 0 := by
    clear_value r5 r6 r7
    apply square_positive_real_im_zero
    · rw [← square, quotient]
      exact Complex.ofReal_im _
    · rw [← square, quotient, Complex.ofReal_re]
      apply div_pos
      · exact positive_re r7 real7 nonnegative7 nz7
      · exact mul_pos (positive_re r5 real5 nonnegative5 nz5) (positive_re r6 real6 nonnegative6 nz6)
  have plus : x + 1 ≠ 0 := fun zero => hnegative (by linear_combination zero)
  have xSquareNe : x ^ 2 - 1 ≠ 0 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
    exact mul_ne_zero dx plus
  let s := T6 a b / (x ^ 2 - 1)
  have sNeZero : s ≠ 0 := div_ne_zero ht6 xSquareNe
  have sReal : s.im = 0 := by
    have relation : (x ^ 2 - 1) / T6 a b = 1 - V a b / T6 a b := by
      rw [sub_div' ht6, one_mul]
      refine congrArg (fun t : ℂ => t / T6 a b) ?_
      change x ^ 2 - 1 = (y + 2 * x) - (y + 2 * x - x ^ 2 + 1)
      ring
    change (T6 a b / (x ^ 2 - 1)).im = 0
    rw [← inv_div, relation, complex_eq_own_real (V a b / T6 a b) vReal]
    norm_num [Complex.sub_im, Complex.inv_im]
  have e5 : y + 2 * x ^ 2 = r5 * (x * (x - 1)) :=
    (div_eq_iff (mul_ne_zero hx dx)).mp (ratio5 a b hx hone ht5).symm
  have e6 : y + 2 * x = s * (x ^ 2 - 1) := (div_eq_iff xSquareNe).mp rfl
  have linear : (r5 - s - 2) * x = s := by
    apply mul_left_cancel₀ dx
    linear_combination e6 - e5
  have xReal : x.im = 0 := by
    by_contra badX
    have imag := congrArg Complex.im linear
    have product : (r5.re - s.re - 2) * x.im = 0 := by
      simpa [Complex.mul_im, Complex.sub_im, Complex.sub_re, real5, sReal] using imag
    have coefficient : r5.re - s.re - 2 = 0 :=
      (mul_eq_zero.mp product).resolve_right badX
    have zero : r5 - s - 2 = 0 := by
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, coefficient, real5, sReal]
    rw [zero, zero_mul] at linear
    exact sNeZero linear.symm
  have yReal : y.im = 0 := by
    have imag := congrArg Complex.im e5
    simpa [Complex.add_im, Complex.mul_im, Complex.sub_im, pow_two, xReal, real5] using imag
  exact nonreal.elim (fun h => h xReal) (fun h => h yReal)

/-- Kowalczyk Lemma 62 at degree four, including every vanishing
trace and determinant factor and the product-minus-one case. -/
theorem kowalczykDegreeFour_some_loopSpectrum (hx : X a b ≠ 0) (hone : X a b ≠ 1)
    (nonreal : (X a b).im ≠ 0 ∨ (Y a b).im ≠ 0) :
    SpectrumAlternatives a b := by
  by_cases hnegative : X a b = -1
  · apply kowalczykDegreeFour_loopSpectrum_of_X_neg_one a b hnegative
    simpa [hnegative] using nonreal
  by_cases ht5 : T5 a b = 0
  · exact kowalczykDegreeFour_loopSpectrum_of_trace5_zero a b hx hone nonreal ht5
  by_cases ht6 : T6 a b = 0
  · exact kowalczykDegreeFour_loopSpectrum_of_trace6_zero a b hx hone nonreal ht6
  by_cases hu : U a b = 0
  · exact kowalczykDegreeFour_loopSpectrum_of_det6_factor_zero a b hx hone nonreal hu
  by_cases hv : V a b = 0
  · exact kowalczykDegreeFour_loopSpectrum_of_trace7_factor_zero a b hx hone nonreal hv
  exact loopSpectrum_of_nonzero_factors a b hx hone hnegative nonreal ht5 ht6 hu hv

end SymPlGH.Bridge
