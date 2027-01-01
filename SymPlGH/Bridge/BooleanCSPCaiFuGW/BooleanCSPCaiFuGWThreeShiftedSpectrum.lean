module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeStarterSpectrum

/-!
# Cubic shifted recursive transitions

Kowalczyk's cubic gadgets `M₁,₂` and `M₂,₁` differ by the scalar
`ab - 1`.  The second transition is the generator followed by the
diagonal binary table `[a²+b, 0, b²+a]`.  This module checks that exact
algebra and the two-gadget spectral alternative.  A physical source
printer for the second diagonal table is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type*} [CommRing K]

/-- The cubic shifted transition matrix `M₂₁`. -/
def kowalczykDegreeThreeM21 (a b : K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![a, 1; 1, b] * Matrix.diagonal ![a ^ 2 + b, b ^ 2 + a]

/-- The degree-three matrix `M21 a b` has trace `a ^ 3 + b ^ 3 + 2 * a * b`. -/
theorem kowalczykDegreeThree_M21_trace (a b : K) :
    (kowalczykDegreeThreeM21 a b).trace =
      a ^ 3 + b ^ 3 + 2 * (a * b) := by
  simp [kowalczykDegreeThreeM21, Matrix.trace_fin_two,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  ring

/-- The degree-three matrix `M21 a b` has determinant `(a * b - 1) * ((a * b) ^ 2 + a * b + a ^ 3 +
    b ^ 3)`. -/
theorem kowalczykDegreeThree_M21_det (a b : K) :
    (kowalczykDegreeThreeM21 a b).det =
      (a * b - 1) * ((a * b) ^ 2 + a * b +
        a ^ 3 + b ^ 3) := by
  simp [kowalczykDegreeThreeM21, Matrix.det_fin_two,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  ring

section Complex

private theorem cubic_real_XY_of_normalized
    (X Y : ℂ) (hXone : X ≠ 1)
    (hdet : (((X - 1) ^ 2 * (X + 1)) / (X - 1) ^ 2).im = 0)
    (htrace : ((Y + 2) / (X - 1)).im = 0) :
    X.im = 0 ∧ Y.im = 0 := by
  have hd : X - 1 ≠ 0 := sub_ne_zero.mpr hXone
  have hd2 : (X - 1) ^ 2 ≠ 0 := pow_ne_zero _ hd
  have hcancel : ((X - 1) ^ 2 * (X + 1)) / (X - 1) ^ 2 = X + 1 := by
    field_simp
  rw [hcancel] at hdet
  have hXreal : X.im = 0 := by
    simpa [Complex.add_im] using hdet
  let T := (Y + 2) / (X - 1)
  have hTreal : T.im = 0 := htrace
  have hYeq : Y + 2 = T * (X - 1) := by
    dsimp [T]
    field_simp
  have hYim := congrArg Complex.im hYeq
  simp [Complex.add_im, Complex.sub_im, Complex.mul_im,
    hTreal, hXreal] at hYim
  exact ⟨hXreal, hYim⟩

/-- Each eigenvalue of `M12` shifted by `a * b - 1` is an eigenvalue of `M21`. -/
theorem kowalczykDegreeThree_M12_root_shift_to_M21
    (a b r : ℂ)
    (hr : (kowalczykDegreeThreeM12 a b).charpoly.IsRoot r) :
    (kowalczykDegreeThreeM21 a b).charpoly.IsRoot (r + (a * b - 1)) := by
  apply complexBinaryMatrix_charpoly_root_shift
    (kowalczykDegreeThreeM12 a b) (kowalczykDegreeThreeM21 a b)
    (a * b - 1) r ?_ ?_ hr
  · rw [kowalczykDegreeThree_M21_trace,
      kowalczykDegreeThreeM12_trace]
    ring
  · rw [kowalczykDegreeThree_M21_det,
      kowalczykDegreeThreeM12_det,
      kowalczykDegreeThreeM12_trace]
    ring

/-- Kowalczyk's cubic shifted-pair spectral alternative.  The factor
and discriminant assumptions are exactly those used for gadgets
`M₁,₂` and `M₂,₁`; physical realization of the second gadget is a
separate obligation. -/
theorem kowalczykDegreeThree_shiftedPair_some_unequalNorm
    (a b : ℂ)
    (hXone : a * b ≠ 1)
    (hXnegativeOne : a * b ≠ -1)
    (hmiddle : (a * b) ^ 2 + a * b + a ^ 3 + b ^ 3 ≠ 0)
    (hdisc : (a ^ 3 + b ^ 3 + 2) ^ 2 -
      4 * ((a * b - 1) ^ 2 * (a * b + 1)) ≠ 0)
    (hnonreal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    BinaryComplexNonsingularUnequalNormSpectrum
        (kowalczykDegreeThreeM12 a b) ∨
      BinaryComplexNonsingularUnequalNormSpectrum
        (kowalczykDegreeThreeM21 a b) := by
  let X := a * b
  let Y := a ^ 3 + b ^ 3
  have hδ : X - 1 ≠ 0 := sub_ne_zero.mpr hXone
  have hdet12 : (kowalczykDegreeThreeM12 a b).det ≠ 0 := by
    rw [kowalczykDegreeThreeM12_det]
    exact mul_ne_zero (pow_ne_zero _ hδ)
      (by
        intro heq
        apply hXnegativeOne
        linear_combination heq)
  have hdet21 : (kowalczykDegreeThreeM21 a b).det ≠ 0 := by
    rw [kowalczykDegreeThree_M21_det]
    exact mul_ne_zero hδ hmiddle
  have hdisc12 : (kowalczykDegreeThreeM12 a b).trace ^ 2 -
      4 * (kowalczykDegreeThreeM12 a b).det ≠ 0 := by
    rw [kowalczykDegreeThreeM12_trace,
      kowalczykDegreeThreeM12_det]
    exact hdisc
  obtain ⟨r, s, hrs, hr12, hs12, htrace12, hrootprod⟩ :=
    complexBinaryMatrix_distinct_charpoly_roots
      (kowalczykDegreeThreeM12 a b) hdisc12
  have hr21 := kowalczykDegreeThree_M12_root_shift_to_M21 a b r hr12
  have hs21 := kowalczykDegreeThree_M12_root_shift_to_M21 a b s hs12
  by_contra hnone
  have hnorm12 : ‖r‖ = ‖s‖ := by
    by_contra hne
    exact hnone (Or.inl ⟨hdet12, r, s,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr12,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hs12, hne⟩)
  have hnorm21 : ‖r + (X - 1)‖ = ‖s + (X - 1)‖ := by
    by_contra hne
    exact hnone (Or.inr ⟨hdet21, _, _,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr21,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hs21, hne⟩)
  have hreal := binaryTransition_equalNorm_shift_trace_det_real
    (kowalczykDegreeThreeM12 a b) r s (X - 1)
    hrs hδ hnorm12 hnorm21 htrace12
    hrootprod
  have hXY : X.im = 0 ∧ Y.im = 0 := by
    apply cubic_real_XY_of_normalized X Y hXone
    · convert hreal.2 using 1
      rw [kowalczykDegreeThreeM12_det]
    · convert hreal.1 using 1
      rw [kowalczykDegreeThreeM12_trace]
  exact hnonreal.elim (fun h => h hXY.1) (fun h => h hXY.2)

end Complex

end SymPlGH.Bridge
