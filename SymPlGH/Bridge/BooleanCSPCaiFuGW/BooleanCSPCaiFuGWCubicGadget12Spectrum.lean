module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicExceptionalMatrices

/-!
# Cubic Gadget 12 on the middle determinant-zero locus

The side branch consists of two looped arms joined at EQ₃ and
reached through a generator. Its diagonal factor is a finite sum
over the arm junction spin.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open scoped Matrix

variable {K : Type} [Field K]

/-- The weight of the double loop at a colour. -/
def doubleLoopWeight (a b : K) (x : Fin 2) : K :=
  ∑ t : Fin 2, guoWilliamsGenerator a b x t * diagonal7 a b t t ^ 2

/-- The diagonal core matrix of Gadget 12. -/
def core12 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsDiagonal (doubleLoopWeight a b 0) (doubleLoopWeight a b 1)

/-- The core matrix `core12` is symmetric. -/
theorem core12_symm (a b : K) : (core12 a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [core12, guoWilliamsDiagonal]

/-- The core matrix `core12` commutes with ring maps into `ℂ`. -/
theorem core12_map (embed : K →+* ℂ) (a b : K) :
    (core12 a b).map embed = core12 (embed a) (embed b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core12, doubleLoopWeight, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator, Fin.sum_univ_two]

/-- The matrix of Gadget 12: the generator times its core. -/
def m12 (a b : K) := guoWilliamsGenerator a b * core12 a b

/-- If `(a * b) ^ 2 + a * b + a ^ 3 + b ^ 3 = 0`, then with `x = a * b`, the matrix `m12 a b` has
    trace `x * (x - 1) ^ 3` and determinant `-x ^ 2 * (x - 1) ^ 5`. -/
theorem m12_middle_trace_det (a b : K) (middle : (a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3) = 0) :
    let x := a * b
    (m12 a b).trace = x * (x - 1) ^ 3 ∧ (m12 a b).det = -x ^ 2 * (x - 1) ^ 5 := by
  let x := a * b
  let y := a ^ 3 + b ^ 3
  refine ⟨?_, ?_⟩
  · calc
      _ = -2 * x ^ 3 + 6 * x ^ 2 + 3 * x * y + y ^ 2 + y := by
        simp [m12, core12, doubleLoopWeight, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator,
          Matrix.trace_fin_two, Fin.sum_univ_two, x, y]
        ring
      _ = _ := by linear_combination (-x ^ 2 + 2 * x + y + 1) * middle
  · calc
      _ = (x - 1) * (x ^ 5 - 5 * x ^ 4 - x ^ 3 * y + 11 * x ^ 3 + 10 * x ^ 2 * y + x ^ 2 +
          5 * x * y ^ 2 + 3 * x * y + y ^ 3 + y ^ 2) := by
        simp [m12, core12, doubleLoopWeight, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator,
          Matrix.det_fin_two, Fin.sum_univ_two, x, y]
        ring
      _ = _ := by
        linear_combination (x ^ 5 - 5 * x ^ 4 + 9 * x ^ 3 - 3 * x ^ 2 - 2 * x +
          y ^ 2 * (x - 1) + y * (-x ^ 3 + 5 * x ^ 2 - 3 * x - 1)) * middle

/-- If `(a b)² + a b + (a³ + b³) = 0` and `a b` or `a³ + b³` is not real, then `m12 a b` is
    nonsingular with eigenvalues of unequal norm. -/
theorem m12_spectrum_of_middle (a b : ℂ)
    (middle : (a * b) ^ 2 + a * b + (a ^ 3 + b ^ 3) = 0)
    (nonreal : (a * b).im ≠ 0 ∨ (a ^ 3 + b ^ 3).im ≠ 0) :
    BinaryComplexNonsingularUnequalNormSpectrum (m12 a b) := by
  let x := a * b
  let y := a ^ 3 + b ^ 3
  have nonrealX : x.im ≠ 0 := by
    intro real
    have h : x ^ 2 + x + y = 0 := middle
    have im := congrArg Complex.im h
    have realY : y.im = 0 := by simp [pow_two, Complex.add_im, Complex.mul_im, real] at im; exact im
    exact nonreal.elim (fun hx => hx real) (fun hy => hy realY)
  have xZero : x ≠ 0 := by intro equal; exact nonrealX (by simp [equal])
  have xSub : x - 1 ≠ 0 := by intro equal; exact nonrealX (by simp [sub_eq_zero.mp equal])
  obtain ⟨trace, det⟩ := m12_middle_trace_det a b middle
  let t := (m12 a b).trace
  let d := (m12 a b).det
  change t = x * (x - 1) ^ 3 at trace
  change d = -x ^ 2 * (x - 1) ^ 5 at det
  have detNonzero : d ≠ 0 := by
    rw [det]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ xZero)) (pow_ne_zero _ xSub)
  apply binaryComplexMatrix_unequalNorm_of_trace_det_phase (m12 a b) detNonzero
  intro phase
  change t * (‖d‖ : ℂ) = star t * d at phase
  have ratio : t ^ 2 = (1 - x) * d := by rw [trace, det]; ring
  have normT : t * star t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [starRingEnd_apply, Complex.ofReal_pow] using Complex.mul_conj' t
  have normD : (1 - x) * (‖d‖ : ℂ) = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
    apply mul_right_cancel₀ detNonzero
    linear_combination t * phase - (‖d‖ : ℂ) * ratio + d * normT
  have im : ((1 - x) * (‖d‖ : ℂ)).im = 0 := by rw [normD]; exact Complex.ofReal_im _
  simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, zero_sub, neg_mul, neg_eq_zero] at im
  exact nonrealX ((mul_eq_zero.mp im).resolve_right (norm_ne_zero_iff.mpr detNonzero))

end SymPlGH.Bridge.KowalczykCubic
