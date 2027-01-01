module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicExceptionalMatrices

/-!
# Cubic spectra on the repeated-root locus of Gadget 10

Gadgets 13 and 14 form a scalar-shifted pair. On either determinant-zero
locus for that pair, Gadgets 15 and 16 have matching nonzero trace and
determinants whose quotient has nonzero imaginary part.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open scoped Matrix

private theorem imag_linear_y (x y : ℂ) (realX : x.im = 0)
    (linear : 3 * x ^ 2 + x + 2 * y = 0) : y.im = 0 := by
  have im := congrArg Complex.im linear
  simp [pow_two, Complex.add_im, Complex.mul_im, realX] at im
  linarith

private theorem m13_trace_formula (a b : ℂ) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    (kowalczykDegreeThreeM13 a b).trace = 2 * x * (x - 1) ^ 2 + repeatedRootEquation x y := by
  rw [kowalczykDegreeThreeM13_trace]
  dsimp only [repeatedRootEquation]
  ring

private theorem m13_det_formula (a b : ℂ) :
    (kowalczykDegreeThreeM13 a b).det = (a * b - 1) ^ 3 * det13Factor (a * b) (a ^ 3 + b ^ 3) :=
  kowalczykDegreeThreeM13_det a b

private theorem m13_distinct (a b : ℂ) (notOne : a * b ≠ 1)
    (repeated : repeatedRootEquation (a * b) (a ^ 3 + b ^ 3) = 0)
    (nonreal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    (kowalczykDegreeThreeM13 a b).trace ^ 2 - 4 * (kowalczykDegreeThreeM13 a b).det ≠ 0 := by
  let x := a * b
  let y := a ^ 3 + b ^ 3
  rw [m13_trace_formula, m13_det_formula, repeated, add_zero]
  change (2 * x * (x - 1) ^ 2) ^ 2 - 4 * ((x - 1) ^ 3 * det13Factor x y) ≠ 0
  have delta : x - 1 ≠ 0 := sub_ne_zero.mpr notOne
  intro disc
  have factor : (-4 * (x - 1) ^ 3) * (3 * x ^ 2 + x + 2 * y) = 0 := by
    dsimp only [det13Factor] at disc
    linear_combination disc
  have line := (mul_eq_zero.mp factor).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 delta))
  have cubic : x * (x - 1) ^ 2 * (9 * x + 8) = 0 := by
    change (y + 2) ^ 2 - 4 * ((x - 1) ^ 2 * (x + 1)) = 0 at repeated
    linear_combination 4 * repeated - (2 * y + 8 - 3 * x ^ 2 - x) * line
  have realX : x.im = 0 := by
    rcases mul_eq_zero.mp cubic with product | other
    · have hx := (mul_eq_zero.mp product).resolve_right (pow_ne_zero 2 delta)
      simp [hx]
    · have im := congrArg Complex.im other
      simp [Complex.add_im, Complex.mul_im] at im
      linarith
  exact nonreal.elim (fun h => h realX) (fun h => h (imag_linear_y x y realX line))

private theorem m14_root_shift (a b r : ℂ) (root : (kowalczykDegreeThreeM13 a b).charpoly.IsRoot r) :
    (m14 a b).charpoly.IsRoot (r + (a * b - 1) ^ 2) := by
  apply complexBinaryMatrix_charpoly_root_shift (kowalczykDegreeThreeM13 a b) (m14 a b)
      ((a * b - 1) ^ 2) r ?_ ?_ root
  · rw [m14_trace, m13_trace_formula]
  · rw [m14_det, m13_det_formula, m13_trace_formula]
    simp only [det13Factor, det14Factor, repeatedRootEquation]
    ring

/-- On the repeated-root locus with `a * b ≠ 1`, nonzero determinant factors and a nonreal
    invariant, one of `M13` and `m14` is nonsingular with eigenvalues of unequal norm. -/
theorem m13_or_m14_spectrum (a b : ℂ) (notOne : a * b ≠ 1)
    (repeated : repeatedRootEquation (a * b) (a ^ 3 + b ^ 3) = 0)
    (det13 : det13Factor (a * b) (a ^ 3 + b ^ 3) ≠ 0)
    (det14 : det14Factor (a * b) (a ^ 3 + b ^ 3) ≠ 0)
    (nonreal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    BinaryComplexNonsingularUnequalNormSpectrum (kowalczykDegreeThreeM13 a b) ∨
      BinaryComplexNonsingularUnequalNormSpectrum (m14 a b) := by
  let x := a * b
  let y := a ^ 3 + b ^ 3
  let delta := (x - 1) ^ 2
  have xSub : x - 1 ≠ 0 := sub_ne_zero.mpr notOne
  have nonzeroDelta : delta ≠ 0 := pow_ne_zero 2 xSub
  have nonzero13 : (kowalczykDegreeThreeM13 a b).det ≠ 0 := by
    rw [m13_det_formula]
    exact mul_ne_zero (pow_ne_zero 3 xSub) det13
  have nonzero14 : (m14 a b).det ≠ 0 := by
    rw [m14_det, repeated, mul_zero, add_zero]
    exact mul_ne_zero (pow_ne_zero 3 xSub) det14
  obtain ⟨r, s, different, rootR, rootS, trace, det⟩ :=
    complexBinaryMatrix_distinct_charpoly_roots (kowalczykDegreeThreeM13 a b)
      (m13_distinct a b notOne repeated nonreal)
  by_contra none
  have norm13 : ‖r‖ = ‖s‖ := by
    by_contra differentNorm
    exact none (Or.inl ⟨nonzero13, r, s, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr rootR,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr rootS, differentNorm⟩)
  have norm14 : ‖r + delta‖ = ‖s + delta‖ := by
    by_contra differentNorm
    exact none (Or.inr ⟨nonzero14, _, _,
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (m14_root_shift a b r rootR),
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (m14_root_shift a b s rootS), differentNorm⟩)
  obtain ⟨realTrace, realDet⟩ := binaryTransition_equalNorm_shift_trace_det_real
    (kowalczykDegreeThreeM13 a b) r s delta different nonzeroDelta norm13 norm14 trace det
  have traceNorm : (kowalczykDegreeThreeM13 a b).trace / delta = 2 * x := by
    rw [m13_trace_formula, repeated, add_zero]
    change (2 * x * delta) / delta = _
    exact mul_div_cancel_right₀ _ nonzeroDelta
  rw [traceNorm] at realTrace
  simp [Complex.mul_im] at realTrace
  have realX : x.im = 0 := by linarith
  let d := (kowalczykDegreeThreeM13 a b).det / delta ^ 2
  have detNorm : d * (x - 1) = det13Factor x y := by
    dsimp only [d, delta]
    rw [m13_det_formula]
    change ((x - 1) ^ 3 * det13Factor x y) / ((x - 1) ^ 2) ^ 2 * (x - 1) = _
    field_simp [xSub]
  have relation : 2 * y = d * (x - 1) - x ^ 3 - 2 * x ^ 2 - x := by
    rw [detNorm, det13Factor]
    ring
  have im := congrArg Complex.im relation
  change d.im = 0 at realDet
  simp [pow_succ, Complex.mul_im, Complex.sub_im, realX, realDet] at im
  exact nonreal.elim (fun h => h realX) (fun h => h (by linarith))

private theorem nonreal_x_of_vanishing_factor (x y : ℂ)
    (factor : det13Factor x y = 0 ∨ det14Factor x y = 0)
    (nonreal : x.im ≠ 0 ∨ y.im ≠ 0) : x.im ≠ 0 := by
  intro realX
  have realY : y.im = 0 := by
    rcases factor with first | second
    · have im := congrArg Complex.im first
      simp [det13Factor, pow_succ, Complex.add_im, Complex.mul_im, realX] at im
      linarith
    · have im := congrArg Complex.im second
      simp [det14Factor, pow_succ, Complex.add_im, Complex.sub_im, Complex.mul_im, realX] at im
      linarith
  exact nonreal.elim (fun h => h realX) (fun h => h realY)

private theorem m15_trace_nonzero (a b : ℂ)
    (nonrealX : (a * b).im ≠ 0)
    (repeated : repeatedRootEquation (a * b) (a ^ 3 + b ^ 3) = 0)
    (factor : det13Factor (a * b) (a ^ 3 + b ^ 3) = 0 ∨ det14Factor (a * b) (a ^ 3 + b ^ 3) = 0) :
    (m15 a b).trace ≠ 0 := by
  let x := a * b
  let y := a ^ 3 + b ^ 3
  change x.im ≠ 0 at nonrealX
  have xZero : x ≠ 0 := by intro eq; exact nonrealX (by simp [eq])
  have xOne : x - 1 ≠ 0 := by
    intro eq
    exact nonrealX (by simp [sub_eq_zero.mp eq])
  have xAnti : x + 1 ≠ 0 := by
    intro eq
    have equal : x = -1 := by linear_combination eq
    exact nonrealX (by simp [equal])
  have repeatEq : (y + 2) ^ 2 - 4 * ((x - 1) ^ 2 * (x + 1)) = 0 := repeated
  rw [m15_trace]
  change -2 * x ^ 3 + 2 * x ^ 2 + x * y + 4 * x + y ^ 2 + 3 * y ≠ 0
  rcases factor with first | second
  · have firstEq : x ^ 3 + 2 * x ^ 2 + x + 2 * y = 0 := first
    have trace : -2 * x ^ 3 + 2 * x ^ 2 + x * y + 4 * x + y ^ 2 + 3 * y = -x * (x - 1) ^ 3 / 2 := by
      linear_combination repeatEq + (x - 1) / 2 * firstEq
    rw [trace]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr xZero) (pow_ne_zero _ xOne)) (by norm_num)
  · have secondEq : x ^ 3 + 4 * x ^ 2 + 2 * y - 1 = 0 := second
    have trace : -2 * x ^ 3 + 2 * x ^ 2 + x * y + 4 * x + y ^ 2 + 3 * y = -(x - 1) * (x ^ 3 - 1) / 2 := by
      linear_combination repeatEq + (x - 1) / 2 * secondEq
    have cube : x ^ 3 - 1 ≠ 0 := by
      intro zero
      have twiceY : y = -2 * x ^ 2 := by linear_combination (secondEq - zero) / 2
      rw [twiceY] at repeatEq
      have product : x * (x - 1) ^ 2 * (x + 1) = 0 := by linear_combination repeatEq / 4
      exact (mul_ne_zero (mul_ne_zero xZero (pow_ne_zero _ xOne)) xAnti) product
    rw [trace]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr xOne) cube) (by norm_num)

/-- On the repeated-root locus with nonzero middle coefficient, a vanishing determinant factor and
    a nonreal invariant, one of `m15` and `m16` is nonsingular with eigenvalues of unequal norm. -/
theorem m15_or_m16_spectrum (a b : ℂ)
    (middle : (a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3) ≠ 0)
    (repeated : repeatedRootEquation (a * b) (a ^ 3 + b ^ 3) = 0)
    (factor : det13Factor (a * b) (a ^ 3 + b ^ 3) = 0 ∨ det14Factor (a * b) (a ^ 3 + b ^ 3) = 0)
    (nonreal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    BinaryComplexNonsingularUnequalNormSpectrum (m15 a b) ∨
      BinaryComplexNonsingularUnequalNormSpectrum (m16 a b) := by
  let x := a * b
  let y := a ^ 3 + b ^ 3
  have nonrealX := nonreal_x_of_vanishing_factor x y factor nonreal
  have xSub : x - 1 ≠ 0 := by intro eq; exact nonrealX (by simp [sub_eq_zero.mp eq])
  have xPlus (t : ℝ) : x + (t : ℂ) ≠ 0 := by
    intro equal
    exact nonrealX (by simpa [Complex.add_im] using congrArg Complex.im equal)
  let common := (x - 1) ^ 3 * (x ^ 2 + x + y)
  have commonNonzero : common ≠ 0 := mul_ne_zero (pow_ne_zero _ xSub) middle
  have det15 : (m15 a b).det = common * (x + 4) := by
    rw [m15_det, repeated, mul_zero, add_zero]
    dsimp only [common, x, y]
    ring
  have det16 : (m16 a b).det = common * (x + 1) := by
    rw [m16_det]
    dsimp only [common, x, y]
    ring
  have nonzero15 : (m15 a b).det ≠ 0 := by rw [det15]; exact mul_ne_zero commonNonzero (by simpa using xPlus 4)
  have nonzero16 : (m16 a b).det ≠ 0 := by rw [det16]; exact mul_ne_zero commonNonzero (by simpa using xPlus 1)
  let t := (m15 a b).trace
  let n15 := ‖(m15 a b).det‖
  let n16 := ‖(m16 a b).det‖
  have traceNonzero : t ≠ 0 := m15_trace_nonzero a b nonrealX repeated factor
  by_contra none
  have phase15 : t * (n15 : ℂ) = star t * (common * (x + 4)) := by
    rw [← det15]
    by_contra different
    exact none (Or.inl (binaryComplexMatrix_unequalNorm_of_trace_det_phase (m15 a b) nonzero15 different))
  have phase16 : t * (n16 : ℂ) = star t * (common * (x + 1)) := by
    rw [← det16]
    change (m15 a b).trace * (n16 : ℂ) = star (m15 a b).trace * (m16 a b).det
    rw [← m16_trace]
    by_contra different
    exact none (Or.inr (binaryComplexMatrix_unequalNorm_of_trace_det_phase (m16 a b) nonzero16 different))
  have phase : (x + 4) * (n16 : ℂ) = (x + 1) * (n15 : ℂ) := by
    apply mul_left_cancel₀ (a := star t * common) (mul_ne_zero (star_ne_zero.mpr traceNonzero) commonNonzero)
    linear_combination (n15 : ℂ) * phase16 - (n16 : ℂ) * phase15
  have normIm := congrArg Complex.im phase
  simp [Complex.add_im, Complex.mul_im] at normIm
  have sameNorm : n16 = n15 := normIm.resolve_right nonrealX
  have nonzeroNorm : (n15 : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nonzero15
  rw [sameNorm] at phase
  have impossible : (3 : ℂ) = 0 := by linear_combination mul_right_cancel₀ nonzeroNorm phase
  norm_num at impossible

end SymPlGH.Bridge.KowalczykCubic
