module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedDegreeFinishers

/-!
# Zero-product finisher family at degrees three and four

When `X = ab = 0` and `Y = a^k+b^k ≠ 0`, Kowalczyk's Lemma 52
uses `F₂, F₂ M₁, F₂ M₁²` in place of the nonzero-product
`F₁/F₃` family. The four zero-side specializations below prove its
normal determinant exactly at the only equality degrees needed here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type*} [Field K]

/-- The printed `M₁` three-coordinate transition of Lemma 52. -/
def guoWilliamsM1 (k : ℕ) (a b : K) :
    Matrix (Fin 3) (Fin 3) K :=
  !![(a ^ k + a * b) ^ 2,
       2 * (a ^ k + a * b) * (a + b ^ (k - 1)),
       (a + b ^ (k - 1)) ^ 2;
     a * (a ^ (k - 1) + b) ^ 2,
       (1 + a * b) * (a ^ (k - 1) + b) * (a + b ^ (k - 1)),
       b * (a + b ^ (k - 1)) ^ 2;
     (a ^ (k - 1) + b) ^ 2,
       2 * (a ^ (k - 1) + b) * (a * b + b ^ k),
       (a * b + b ^ k) ^ 2]

/-- The two nonzero output rows of Lemma 52's `F₂`. -/
def guoWilliamsF2 (k : ℕ) (a b : K) :
    Matrix (Fin 2) (Fin 3) K :=
  !![a ^ (k - 2), 0, 1; 1, 0, b ^ (k - 2)]

/-- For `a = 0` the degree-four finisher normal matrix has determinant `4 * b ^ 28`. -/
theorem guoWilliamsF2M1_degreeFour_zeroLeft_det
    (b : K) :
    (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily
        (guoWilliamsF2 4 (0 : K) b)
        (guoWilliamsM1 4 (0 : K) b))).det =
      4 * b ^ 28 := by
  simp [guoWilliamsFinisherNormalMatrix,
    guoWilliamsThreeFinisherFamily,
    guoWilliamsF2, guoWilliamsM1,
    Matrix.det_fin_three, cross_apply]
  ring

/-- For `b = 0` the degree-four finisher normal matrix has determinant `-(4 * a ^ 28)`. -/
theorem guoWilliamsF2M1_degreeFour_zeroRight_det
    (a : K) :
    (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily
        (guoWilliamsF2 4 a (0 : K))
        (guoWilliamsM1 4 a (0 : K)))).det =
      -(4 * a ^ 28) := by
  simp [guoWilliamsFinisherNormalMatrix,
    guoWilliamsThreeFinisherFamily,
    guoWilliamsF2, guoWilliamsM1,
    Matrix.det_fin_three, cross_apply]
  ring

/-- The same `X=0,Y≠0` determinant premise at equality degree four. -/
theorem guoWilliamsF2M1_degreeFour_det_ne_zero
    [CharZero K] (a b : K)
    (hX : a * b = 0) (hY : a ^ 4 + b ^ 4 ≠ 0) :
    (guoWilliamsFinisherNormalMatrix
      (guoWilliamsThreeFinisherFamily
        (guoWilliamsF2 4 a b)
        (guoWilliamsM1 4 a b))).det ≠ 0 := by
  rcases mul_eq_zero.mp hX with ha | hb
  · subst a
    rw [guoWilliamsF2M1_degreeFour_zeroLeft_det]
    have hb' : b ≠ 0 := by
      intro hzero
      exact hY (by simp [hzero])
    exact mul_ne_zero (by norm_num) (pow_ne_zero 28 hb')
  · subst b
    rw [guoWilliamsF2M1_degreeFour_zeroRight_det]
    have ha' : a ≠ 0 := by
      intro hzero
      exact hY (by simp [hzero])
    exact neg_ne_zero.mpr
      (mul_ne_zero (by norm_num) (pow_ne_zero 28 ha'))

end SymPlGH.Bridge
