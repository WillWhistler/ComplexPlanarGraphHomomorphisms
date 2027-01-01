module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWKowalczykDegreeFourSpectrum

/-!
# Kowalczyk Lemma 55, zero-product recursive transition

When `ab=0`, the `M₁,₃` transition has determinant one. If its
trace is nonreal, its two complex eigenvalues have unequal norms.
This is the source's single-gadget exception to the four-transition
regular case; it does not use any physical gadget claims.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

/-- A complex two-by-two transition of determinant one and nonreal
trace has two nonzero eigenvalues of unequal norm. -/
theorem complexBinaryMatrix_det_one_nonreal_trace_unequalNormSpectrum
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det = 1) (htrace : M.trace.im ≠ 0) :
    BinaryComplexNonsingularUnequalNormSpectrum M := by
  have hdisc : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro hzero
    have hfactor : (M.trace - 2) * (M.trace + 2) = 0 := by
      rw [hdet] at hzero
      linear_combination hzero
    rcases mul_eq_zero.mp hfactor with hplus | hminus
    · have hval : M.trace = 2 := sub_eq_zero.mp hplus
      exact htrace (by rw [hval]; simp)
    · have hval : M.trace = -2 := by linear_combination hminus
      exact htrace (by rw [hval]; simp)
  obtain ⟨r, s, hrs, hr, hs, hsum, hprod⟩ :=
    complexBinaryMatrix_distinct_charpoly_roots M hdisc
  have hproduct : r * s = 1 := by rw [← hprod, hdet]
  have hnorm : ‖r‖ ≠ ‖s‖ := by
    intro heq
    have hnormSquare : ‖r‖ ^ 2 = 1 := by
      have hnormProduct := congrArg norm hproduct
      rw [norm_mul, norm_one, ← heq] at hnormProduct
      simpa only [pow_two] using hnormProduct
    have hnormR : ‖r‖ = 1 := by
      nlinarith [norm_nonneg r]
    have hconjProduct : r * star r = 1 := by
      calc
        r * star r = (‖r‖ ^ 2 : ℂ) := by
          simpa only [starRingEnd_apply] using Complex.mul_conj' r
        _ = 1 := by rw [hnormR]; norm_num
    have hr0 : r ≠ 0 := by
      intro hz
      simp [hz] at hproduct
    have hsConj : s = star r :=
      mul_left_cancel₀ hr0 (hproduct.trans hconjProduct.symm)
    have hstarIm : (star r).im = -r.im := by
      simpa only [starRingEnd_apply] using Complex.conj_im r
    have htraceReal : M.trace.im = 0 := by
      rw [hsum, hsConj, Complex.add_im, hstarIm]
      ring
    exact htrace htraceReal
  refine ⟨by rw [hdet]; norm_num, r, s, ?_, ?_, hnorm⟩
  · exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  · exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hs

/-- Lemma 55 at degree four. `X=ab=0` forces `det M₁,₃=1`, while
`Y=a⁴+b⁴` nonreal forces its trace to be nonreal. -/
theorem kowalczykDegreeFour_M13_unequalNorm_of_X_zero
    (a b : ℂ)
    (hX : kowalczykDegreeFourX a b = 0)
    (hY : (kowalczykDegreeFourY a b).im ≠ 0) :
    BinaryComplexNonsingularUnequalNormSpectrum
      (kowalczykDegreeFourM13 a b) := by
  apply complexBinaryMatrix_det_one_nonreal_trace_unequalNormSpectrum
  · rw [kowalczykDegreeFour_M13_det, hX]
    norm_num
  · rw [kowalczykDegreeFour_M13_trace]
    simpa using hY

end SymPlGH.Bridge
