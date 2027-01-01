module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherProjectiveColors

/-!
# Concrete degree-three and degree-four finisher matrices

These are the finite-arity specializations of Kowalczyk's Lemma 52.
`M₂` is its binary-recursive three-coordinate transition; `F₁` at
arity three and `F₃` at arity four retain the first and last rows of
the printed three-row finisher. The determinant of the three cross
product normals is checked against the paper's formulas.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type*} [Field K]

/-- Lemma 52's `M₂` at a fixed equality degree. -/
def guoWilliamsM2 (k : ℕ) (a b : K) :
    Matrix (Fin 3) (Fin 3) K :=
  !![a ^ k, 2 * a, b ^ (k - 2);
     a ^ (k - 1), 1 + a * b, b ^ (k - 1);
     a ^ (k - 2), 2 * b, b ^ k]

/-- Degree-three `F₁`, retaining its two nonzero output rows. -/
def guoWilliamsF1DegreeThree (a b : K) :
    Matrix (Fin 2) (Fin 3) K :=
  !![a, 0, 1; 1, 0, b]

/-- Degree-four `F₃`, retaining its two nonzero output rows. -/
def guoWilliamsF3DegreeFour :
    Matrix (Fin 2) (Fin 3) K :=
  !![1, 0, 0; 0, 0, 1]

/-- The three fixed-degree finishers are `F, F M₂, F M₂²`. -/
def guoWilliamsThreeFinisherFamily
    (F : Matrix (Fin 2) (Fin 3) K)
    (M : Matrix (Fin 3) (Fin 3) K) :
    Fin 3 → Matrix (Fin 2) (Fin 3) K :=
  ![F, F * M, F * M * M]

/-- Lemma 52's degree-three normal determinant. -/
theorem guoWilliamsF1DegreeThree_normal_det
    (a b : K) :
    (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily
        (guoWilliamsF1DegreeThree a b)
        (guoWilliamsM2 3 a b))).det =
      4 * (a * b) * (a * b - 1) ^ 7 * (a ^ 3 - b ^ 3) := by
  simp [guoWilliamsFinisherNormalMatrix,
    guoWilliamsThreeFinisherFamily,
    guoWilliamsF1DegreeThree, guoWilliamsM2,
    Matrix.det_fin_three, cross_apply]
  ring

/-- Lemma 52's degree-four normal determinant. -/
theorem guoWilliamsF3DegreeFour_normal_det
    (a b : K) :
    (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily
        (guoWilliamsF3DegreeFour (K := K))
        (guoWilliamsM2 4 a b))).det =
      4 * (a * b) ^ 2 * (a * b - 1) ^ 4 *
        (a ^ 4 - b ^ 4) := by
  simp [guoWilliamsFinisherNormalMatrix,
    guoWilliamsThreeFinisherFamily,
    guoWilliamsF3DegreeFour, guoWilliamsM2,
    Matrix.det_fin_three, cross_apply]
  ring

/-- The exact degree-three hypotheses used by Lemma 52 make its
three finisher normals an invertible coordinate matrix. -/
theorem guoWilliamsF1DegreeThree_normal_det_ne_zero
    [CharZero K] (a b : K)
    (hX : a * b ≠ 0) (hXone : a * b ≠ 1)
    (hpower : a ^ 3 ≠ b ^ 3) :
    (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily
        (guoWilliamsF1DegreeThree a b)
        (guoWilliamsM2 3 a b))).det ≠ 0 := by
  rw [guoWilliamsF1DegreeThree_normal_det]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (by norm_num) hX)
      (pow_ne_zero 7 (sub_ne_zero.mpr hXone)))
    (sub_ne_zero.mpr hpower)

/-- The corresponding degree-four hypotheses make `F₃,M₂`
projectively separating. -/
theorem guoWilliamsF3DegreeFour_normal_det_ne_zero
    [CharZero K] (a b : K)
    (hX : a * b ≠ 0) (hXone : a * b ≠ 1)
    (hpower : a ^ 4 ≠ b ^ 4) :
    (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily
        (guoWilliamsF3DegreeFour (K := K))
        (guoWilliamsM2 4 a b))).det ≠ 0 := by
  rw [guoWilliamsF3DegreeFour_normal_det]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
      (pow_ne_zero 4 (sub_ne_zero.mpr hXone)))
    (sub_ne_zero.mpr hpower)

end SymPlGH.Bridge
