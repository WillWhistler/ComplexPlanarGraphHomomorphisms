module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeShiftedSpectrum

/-!
# Cubic product-minus-one spectrum

At `ab = -1`, Kowalczyk's first cubic shifted transition is
singular.  The second, physically realized `M₂,₁`, has the exact
characteristic roots `Y = a³+b³` and `-2`.  Thus a nonreal `Y` outside
the radius-two circle gives a nonsingular unequal-norm spectrum.
The radius-two case uses another transition in the thesis.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

/-- For `a * b = -1` with `a ^ 3 + b ^ 3` nonreal and of norm other than `2`, `M21` is nonsingular
    with eigenvalues of unequal norm. -/
theorem kowalczykDegreeThree_M21_unequalNorm_of_X_negativeOne
    (a b : ℂ) (hX : a * b = -1)
    (hYim : (a ^ 3 + b ^ 3).im ≠ 0)
    (hYnorm : ‖a ^ 3 + b ^ 3‖ ≠ 2) :
    BinaryComplexNonsingularUnequalNormSpectrum
      (kowalczykDegreeThreeM21 a b) := by
  let Y := a ^ 3 + b ^ 3
  have hYnonzero : Y ≠ 0 := by
    intro zero
    exact hYim (by simp [Y, zero])
  have hdet : (kowalczykDegreeThreeM21 a b).det = -2 * Y := by
    rw [kowalczykDegreeThree_M21_det, hX]
    dsimp [Y]
    ring
  have htrace : (kowalczykDegreeThreeM21 a b).trace = Y - 2 := by
    rw [kowalczykDegreeThree_M21_trace, hX]
    dsimp [Y]
    ring
  have hrootY : (kowalczykDegreeThreeM21 a b).charpoly.IsRoot Y := by
    change (kowalczykDegreeThreeM21 a b).charpoly.eval Y = 0
    simp [Matrix.charpoly_fin_two, htrace, hdet]
    ring
  have hrootNegTwo :
      (kowalczykDegreeThreeM21 a b).charpoly.IsRoot (-2 : ℂ) := by
    change (kowalczykDegreeThreeM21 a b).charpoly.eval (-2 : ℂ) = 0
    simp [Matrix.charpoly_fin_two, htrace, hdet]
    ring
  refine ⟨?_, Y, -2,
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootY,
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootNegTwo, ?_⟩
  · rw [hdet]
    exact mul_ne_zero (by norm_num) hYnonzero
  · simpa [Y] using hYnorm

end SymPlGH.Bridge
