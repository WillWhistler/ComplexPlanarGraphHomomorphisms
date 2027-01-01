module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWKowalczykDegreeFourSpectrum

/-!
# Trace ratios in Kowalczyk's three-gadget degree-four argument

At equality degree four, the two individual transitions are
(M_{4,0}) and (M_{2,2}). Their product supplies the third matrix
in the trace-ratio comparison of Lemma 62.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

/-- If no nonsingular unequal-norm pair exists for an invertible
two-by-two complex matrix, its trace squared divided by determinant
is a nonnegative real number. -/
theorem complexBinaryTraceRatio_nonnegative_of_noUnequalNorm
    (M : Matrix (Fin 2) (Fin 2) ℂ) (detNeZero : M.det ≠ 0)
    (noSpectrum : ¬ BinaryComplexNonsingularUnequalNormSpectrum M) :
    (M.trace ^ 2 / M.det).im = 0 ∧ 0 ≤ (M.trace ^ 2 / M.det).re := by
  by_cases repeated : M.trace ^ 2 - 4 * M.det = 0
  · have ratio : M.trace ^ 2 / M.det = 4 := by
      apply (div_eq_iff detNeZero).mpr
      exact sub_eq_zero.mp repeated
    rw [ratio]
    norm_num
  obtain ⟨r, s, _, hr, hs, trace, det⟩ := complexBinaryMatrix_distinct_charpoly_roots M repeated
  have equalNorm : ‖r‖ = ‖s‖ := by
    by_contra distinct
    apply noSpectrum
    exact ⟨detNeZero, r, s, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hs, distinct⟩
  have product : r * s ≠ 0 := det ▸ detNeZero
  have rNeZero := left_ne_zero_of_mul product
  have sNeZero := right_ne_zero_of_mul product
  let u := r / s
  have uNeZero : u ≠ 0 := div_ne_zero rNeZero sNeZero
  have normOne : ‖u‖ = 1 := by
    rw [show u = r / s from rfl, norm_div, equalNorm, div_self (norm_ne_zero_iff.mpr sNeZero)]
  have reciprocal : star u = u⁻¹ := by
    apply mul_left_cancel₀ uNeZero
    calc
      u * star u = (‖u‖ ^ 2 : ℂ) := by
        simpa only [starRingEnd_apply] using Complex.mul_conj' u
      _ = 1 := by rw [normOne]; norm_num
      _ = u * u⁻¹ := (mul_inv_cancel₀ uNeZero).symm
  have ratio : M.trace ^ 2 / M.det = u + star u + 2 := by
    rw [trace, det, reciprocal]
    dsimp [u]
    rw [inv_div]
    field_simp [rNeZero, sNeZero]
    ring
  rw [ratio]
  have bound : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  rw [normOne] at bound
  have lower : -1 ≤ u.re := (abs_le.mp bound).1
  have starIm : (star u).im = -u.im := Complex.conj_im u
  have starRe : (star u).re = u.re := Complex.conj_re u
  have twoIm : (2 : ℂ).im = 0 := by norm_num
  have twoRe : (2 : ℂ).re = 2 := by norm_num
  constructor
  · rw [Complex.add_im, Complex.add_im, starIm, twoIm]
    ring
  · rw [Complex.add_re, Complex.add_re, starRe, twoRe]
    linarith

/-- A nonsingular complex two-by-two matrix whose trace ratio is
nonreal or has negative real part has an unequal-norm eigenpair. -/
theorem complexBinarySpectrum_of_traceRatio
    (M : Matrix (Fin 2) (Fin 2) ℂ) (detNeZero : M.det ≠ 0)
    (outside : (M.trace ^ 2 / M.det).im ≠ 0 ∨ (M.trace ^ 2 / M.det).re < 0) :
    BinaryComplexNonsingularUnequalNormSpectrum M := by
  by_contra noSpectrum
  obtain ⟨real, nonnegative⟩ := complexBinaryTraceRatio_nonnegative_of_noUnequalNorm M detNeZero noSpectrum
  exact outside.elim (fun h => h real) (fun h => (not_lt_of_ge nonnegative) h)

/-- The third matrix of the degree-four syzygy is the product of
the two individual loop transitions. -/
def kowalczykDegreeFourLoopProduct (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  kowalczykDegreeFourM40 a b * kowalczykDegreeFourM22 a b

/-- The degree-four loop product has trace `(Y + 2 * X ^ 2) * (Y + 2 * X - X ^ 2 + 1)`. -/
theorem kowalczykDegreeFour_loopProduct_trace (a b : ℂ) :
    let X := kowalczykDegreeFourX a b
    let Y := kowalczykDegreeFourY a b
    (kowalczykDegreeFourLoopProduct a b).trace =
      (Y + 2 * X ^ 2) * (Y + 2 * X - X ^ 2 + 1) := by
  simp [kowalczykDegreeFourLoopProduct, kowalczykDegreeFourX, kowalczykDegreeFourY,
    kowalczykDegreeFourM40, kowalczykDegreeFourM22, kowalczykDegreeFourBase,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- The degree-four loop product has determinant `(X - 1) ^ 2 * X * (Y + 2 * X ^ 2) * (Y + X + X ^
    3)`. -/
theorem kowalczykDegreeFour_loopProduct_det (a b : ℂ) :
    let X := kowalczykDegreeFourX a b
    let Y := kowalczykDegreeFourY a b
    (kowalczykDegreeFourLoopProduct a b).det =
      (X - 1) ^ 2 * X * (Y + 2 * X ^ 2) * (Y + X + X ^ 3) := by
  dsimp only
  rw [kowalczykDegreeFourLoopProduct, Matrix.det_mul, kowalczykDegreeFour_M40_det, kowalczykDegreeFour_M22_det]
  ring

end SymPlGH.Bridge
