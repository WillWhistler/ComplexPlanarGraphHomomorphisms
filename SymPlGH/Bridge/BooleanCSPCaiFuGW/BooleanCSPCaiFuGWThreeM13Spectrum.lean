module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeNegativeOneSpectrum

/-!
# Cubic gadget 13 on the radius-two product-minus-one locus

The displayed matrix is Kowalczyk's literal unary gadget 13 transition
(thesis Lemma 29).  This module checks its polynomial trace and determinant,
then proves the unequal-norm spectral conclusion on the remaining radius-two
circle.  Its physical planar boundary and paid printer are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

noncomputable section

variable {K : Type} [Field K]

/-- The matrix of cubic gadget 13. -/
def kowalczykDegreeThreeM13 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a ^ 6 + 3 * a ^ 3 + 3 * a * b + b ^ 3,
      a ^ 4 + 2 * a ^ 2 * b + a * b ^ 3 + a + b ^ 5 + 2 * b ^ 2;
     a ^ 5 + a ^ 3 * b + 2 * a ^ 2 + 2 * a * b ^ 2 + b ^ 4 + b,
      a ^ 3 + 3 * a * b + b ^ 6 + 3 * b ^ 3]

/-- The trace of `M13 a b` is `-2 (ab)^3 + 6 ab + (a^3 + b^3)^2 + 4 (a^3 + b^3)`. -/
theorem kowalczykDegreeThreeM13_trace (a b : ℂ) :
    (kowalczykDegreeThreeM13 a b).trace =
      -2 * (a * b) ^ 3 + 6 * (a * b) +
        (a ^ 3 + b ^ 3) ^ 2 + 4 * (a ^ 3 + b ^ 3) := by
  simp [kowalczykDegreeThreeM13, Matrix.trace_fin_two]
  ring

/-- The determinant of `M13 a b` is `(ab - 1)^3 ((ab)^3 + 2 (ab)^2 + ab + 2 (a^3 + b^3))`. -/
theorem kowalczykDegreeThreeM13_det (a b : ℂ) :
    (kowalczykDegreeThreeM13 a b).det =
      (a * b - 1) ^ 3 *
        ((a * b) ^ 3 + 2 * (a * b) ^ 2 + a * b +
          2 * (a ^ 3 + b ^ 3)) := by
  simp [kowalczykDegreeThreeM13, Matrix.det_fin_two]
  ring

/-- For `a * b = -1`, the trace of `M13` is `Y ^ 2 + 4 * Y - 4` with `Y = a ^ 3 + b ^ 3`. -/
theorem kowalczykDegreeThreeM13_trace_negativeOne
    (a b : ℂ) (hX : a * b = -1) :
    (kowalczykDegreeThreeM13 a b).trace =
      (a ^ 3 + b ^ 3) ^ 2 + 4 * (a ^ 3 + b ^ 3) - 4 := by
  rw [kowalczykDegreeThreeM13_trace, hX]
  ring

/-- For `a * b = -1`, the determinant of `M13` is `-16 * (a ^ 3 + b ^ 3)`. -/
theorem kowalczykDegreeThreeM13_det_negativeOne
    (a b : ℂ) (hX : a * b = -1) :
    (kowalczykDegreeThreeM13 a b).det =
      -16 * (a ^ 3 + b ^ 3) := by
  rw [kowalczykDegreeThreeM13_det, hX]
  ring

/-- If the two characteristic roots have equal norms, trace and determinant
obey the conjugate phase relation.  Its contrapositive is useful for
complex transitions whose determinant is not positive real. -/
private theorem binaryComplex_equalNorm_trace_det_phase
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (r s : ℂ) (hsum : r + s = M.trace)
    (hprod : r * s = M.det) (hnorm : ‖r‖ = ‖s‖) :
    M.trace * (‖M.det‖ : ℂ) = star M.trace * M.det := by
  have hnormsq : ((‖r‖ ^ 2 : ℝ) : ℂ) = r * star r := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using
      (Complex.mul_conj' r).symm
  have hnormsqS : ((‖s‖ ^ 2 : ℝ) : ℂ) = s * star s := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using
      (Complex.mul_conj' s).symm
  have hsame : r * star r = s * star s := by
    calc
      r * star r = ((‖r‖ ^ 2 : ℝ) : ℂ) := hnormsq.symm
      _ = ((‖s‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
      _ = s * star s := hnormsqS
  have hdetnorm : (‖M.det‖ : ℂ) = r * star r := by
    rw [← hprod, norm_mul, ← hnorm]
    simpa only [pow_two, Complex.ofReal_mul] using hnormsq
  rw [← hsum, hdetnorm, ← hprod]
  rw [star_add]
  calc
    (r + s) * (r * star r) =
        (star r + star s) * (r * s) := by
          linear_combination r * hsame

/-- A phase mismatch forces distinct characteristic-root norms. -/
theorem binaryComplexMatrix_unequalNorm_of_trace_det_phase
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det ≠ 0)
    (hphase : M.trace * (‖M.det‖ : ℂ) ≠
      star M.trace * M.det) :
    BinaryComplexNonsingularUnequalNormSpectrum M := by
  have hdisc : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro hz
    have htraceSq : M.trace ^ 2 = 4 * M.det := sub_eq_zero.mp hz
    have hphaseEq := binaryComplex_equalNorm_trace_det_phase M
      (M.trace / 2) (M.trace / 2) (by ring)
      (by calc
        (M.trace / 2) * (M.trace / 2) = M.trace ^ 2 / 4 := by ring
        _ = M.det := by rw [htraceSq]; ring)
      rfl
    exact hphase hphaseEq
  obtain ⟨r, s, _, hr, hs, hsum, hprod⟩ :=
    complexBinaryMatrix_distinct_charpoly_roots M hdisc
  have hnorm : ‖r‖ ≠ ‖s‖ := by
    intro heq
    exact hphase (binaryComplex_equalNorm_trace_det_phase
      M r s hsum.symm hprod.symm heq)
  exact ⟨hdet, r, s,
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr,
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hs, hnorm⟩

private theorem kowalczykDegreeThreeM13_radiusTwo_phase
    (Y : ℂ) (hYnorm : ‖Y‖ = 2)
    (hYim : Y.im ≠ 0) (hYsquare : Y ^ 2 + 4 ≠ 0) :
    (Y ^ 2 + 4 * Y - 4) * (32 : ℂ) ≠
      star (Y ^ 2 + 4 * Y - 4) * (-16 * Y) := by
  have hYzero : Y ≠ 0 := by
    intro hz
    exact hYim (by simp [hz])
  have hYnotNegTwo : Y + 2 ≠ 0 := by
    intro hz
    have hvalue : Y = -2 := by linear_combination hz
    exact hYim (by simp [hvalue])
  have hYstar : Y * star Y = 4 := by
    have h := Complex.mul_conj' Y
    rw [hYnorm] at h
    norm_num at h
    simpa only [starRingEnd_apply] using h
  intro heq
  simp only [star_sub, star_add, star_mul, star_pow, star_ofNat] at heq
  have hfactor : 32 * ((Y + 2) * (Y ^ 2 + 4)) = 0 := by
    have hYstarZero : Y * star Y - 4 = 0 := sub_eq_zero.mpr hYstar
    linear_combination Y * heq -
      16 * (Y * star Y + 4 * Y + 4) * hYstarZero
  have hzero : (Y + 2) * (Y ^ 2 + 4) = 0 := by
    exact (mul_eq_zero.mp hfactor).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hzero with hleft | hright
  · exact hYnotNegTwo hleft
  · exact hYsquare hright

/-- For `a b = -1` and `‖a ^ 3 + b ^ 3‖ = 2` with nonreal sum, `M13` has eigenvalues of unequal
    norm. -/
theorem kowalczykDegreeThree_M13_unequalNorm_of_X_negativeOne_radiusTwo
    (a b : ℂ) (hX : a * b = -1)
    (hYnorm : ‖a ^ 3 + b ^ 3‖ = 2)
    (hYim : (a ^ 3 + b ^ 3).im ≠ 0)
    (hYsquare : (a ^ 3 + b ^ 3) ^ 2 + 4 ≠ 0) :
    BinaryComplexNonsingularUnequalNormSpectrum
      (kowalczykDegreeThreeM13 a b) := by
  let Y : ℂ := a ^ 3 + b ^ 3
  have hYzero : Y ≠ 0 := by
    intro hz
    exact hYim (by simp [Y, hz])
  have hdet : (kowalczykDegreeThreeM13 a b).det = -16 * Y := by
    simpa only [Y] using kowalczykDegreeThreeM13_det_negativeOne a b hX
  have htrace : (kowalczykDegreeThreeM13 a b).trace =
      Y ^ 2 + 4 * Y - 4 := by
    simpa only [Y] using kowalczykDegreeThreeM13_trace_negativeOne a b hX
  have hdetnorm : ‖(kowalczykDegreeThreeM13 a b).det‖ = 32 := by
    rw [hdet, norm_mul]
    have hYnorm' : ‖Y‖ = 2 := hYnorm
    norm_num [hYnorm']
  have hphase : (kowalczykDegreeThreeM13 a b).trace *
        (‖(kowalczykDegreeThreeM13 a b).det‖ : ℂ) ≠
      star (kowalczykDegreeThreeM13 a b).trace *
        (kowalczykDegreeThreeM13 a b).det := by
    rw [htrace, hdetnorm, hdet]
    exact kowalczykDegreeThreeM13_radiusTwo_phase Y hYnorm hYim hYsquare
  apply binaryComplexMatrix_unequalNorm_of_trace_det_phase
  · rw [hdet]
    exact mul_ne_zero (by norm_num) hYzero
  · exact hphase

/-- Full spectral content of Kowalczyk's cubic Lemma 29.  The two
physical recursive transitions are gadget 11 (`M₂,₁`) and gadget 13.
The exceptional `Y = ±2i` points are precisely the tractable cases
in the thesis's product-minus-one branch. -/
theorem kowalczykDegreeThree_negativeOne_some_unequalNorm
    (a b : ℂ) (hX : a * b = -1)
    (hYim : (a ^ 3 + b ^ 3).im ≠ 0)
    (hYplus : a ^ 3 + b ^ 3 ≠ 2 * Complex.I)
    (hYminus : a ^ 3 + b ^ 3 ≠ -(2 * Complex.I)) :
    BinaryComplexNonsingularUnequalNormSpectrum
        (kowalczykDegreeThreeM21 a b) ∨
      BinaryComplexNonsingularUnequalNormSpectrum
        (kowalczykDegreeThreeM13 a b) := by
  let Y : ℂ := a ^ 3 + b ^ 3
  by_cases hnorm : ‖Y‖ = 2
  · right
    have hfactor : Y ^ 2 + 4 =
        (Y - 2 * Complex.I) * (Y + 2 * Complex.I) := by
      calc
        Y ^ 2 + 4 = Y ^ 2 - 4 * Complex.I ^ 2 := by
          rw [Complex.I_sq]
          ring
        _ = (Y - 2 * Complex.I) * (Y + 2 * Complex.I) := by ring
    have hsquare : Y ^ 2 + 4 ≠ 0 := by
      rw [hfactor]
      exact mul_ne_zero
        (sub_ne_zero.mpr hYplus)
        (by
          intro hz
          apply hYminus
          dsimp [Y] at hz ⊢
          linear_combination hz)
    exact kowalczykDegreeThree_M13_unequalNorm_of_X_negativeOne_radiusTwo
      a b hX hnorm hYim hsquare
  · left
    exact kowalczykDegreeThree_M21_unequalNorm_of_X_negativeOne
      a b hX hYim hnorm

end

end SymPlGH.Bridge
