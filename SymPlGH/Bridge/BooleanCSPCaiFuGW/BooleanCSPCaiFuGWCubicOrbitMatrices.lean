module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicOrbitPolynomials
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticOrbitMatrices

/-!
# Exact three-coordinate matrices for cubic Gadgets 4, 7 and 9

The three literal diagrams differ in the effective right bridge
between the two exterior EQ₃ vertices. The middle weight for Gadget 7
is the generator wrapped around the diagonal loop factor. Gadget 9
wraps the generator around two parallel edges instead.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open scoped Matrix
open KowalczykQuartic (weightedTransfer doubledWeight starter orbitColumns_fin_three)

variable {K : Type} [Field K]

/-- The diagonal matrix `diag(a² + b, a + b²)`. -/
def diagonal7 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsDiagonal (a ^ 2 + b) (a + b ^ 2)

/-- The weight matrix of Gadget 7. -/
def weight7 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsGenerator a b * diagonal7 a b * guoWilliamsGenerator a b

/-- The weight matrix of Gadget 9. -/
def weight9 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  guoWilliamsGenerator a b * doubledWeight a b * guoWilliamsGenerator a b

/-- The weighted transfer matrix of Gadget 4. -/
def m4 (a b : K) := weightedTransfer a b (guoWilliamsGenerator a b)
/-- The weighted transfer matrix of Gadget 7. -/
def m7 (a b : K) := weightedTransfer a b (weight7 a b)
/-- The weighted transfer matrix of Gadget 9. -/
def m9 (a b : K) := weightedTransfer a b (weight9 a b)

/-- With `x = ab` and `y = a³ + b³`, the quadratic, linear and constant coefficients of the
    Guo–Williams cubic of Gadget 4 are `b4 x y`, `(x - 1) c4 x y` and `(x - 1)³ d4 x`. -/
theorem m4_coefficients (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    guoWilliamsCubicQuadraticCoefficient (m4 a b) = b4 x y ∧
      guoWilliamsCubicLinearCoefficient (m4 a b) = (x - 1) * c4 x y ∧
      guoWilliamsCubicConstantCoefficient (m4 a b) = (x - 1) ^ 3 * d4 x := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [guoWilliamsCubicQuadraticCoefficient, guoWilliamsCubicLinearCoefficient,
      guoWilliamsCubicConstantCoefficient, Matrix.det_fin_three, m4, weightedTransfer,
      guoWilliamsGenerator, b4, c4, d4] <;> ring

/-- With `x = ab` and `y = a³ + b³`, the quadratic, linear and constant characteristic coefficients
    of `m7 a b` are `b7 x y`, `(x - 1) c7 x y` and `(x - 1)³ d7 x y`. -/
theorem m7_coefficients (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    guoWilliamsCubicQuadraticCoefficient (m7 a b) = b7 x y ∧
      guoWilliamsCubicLinearCoefficient (m7 a b) = (x - 1) * c7 x y ∧
      guoWilliamsCubicConstantCoefficient (m7 a b) = (x - 1) ^ 3 * d7 x y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [guoWilliamsCubicQuadraticCoefficient, guoWilliamsCubicLinearCoefficient,
      guoWilliamsCubicConstantCoefficient, Matrix.det_fin_three, m7, weightedTransfer,
      weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator, Matrix.mul_apply,
      Fin.sum_univ_two, b7, c7, d7] <;> ring

/-- With `x = ab` and `y = a³ + b³`, the quadratic, linear and constant characteristic coefficients
    of `m9 a b` are `b9 x y`, `(x - 1) c9 x y` and `(x - 1)³` times `d9`. -/
theorem m9_coefficients (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    guoWilliamsCubicQuadraticCoefficient (m9 a b) = b9 x y ∧
      guoWilliamsCubicLinearCoefficient (m9 a b) = (x - 1) * c9 x y ∧
      guoWilliamsCubicConstantCoefficient (m9 a b) = (x - 1) ^ 3 * d9 x y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [guoWilliamsCubicQuadraticCoefficient, guoWilliamsCubicLinearCoefficient,
      guoWilliamsCubicConstantCoefficient, Matrix.det_fin_three, m9, weightedTransfer,
      weight9, doubledWeight, guoWilliamsGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      b9, c9, d9] <;> ring

/-- The cyclic orbit determinant of Gadget 4 is `(ab - 1)^4 (b³ - a³)`. -/
theorem m4_cyclicDet (a b : K) :
    (guoWilliamsCyclicOrbitColumns (m4 a b) (starter a b)).det =
      (a * b - 1) ^ 4 * (b ^ 3 - a ^ 3) := by
  rw [orbitColumns_fin_three, Matrix.det_fin_three]
  simp [m4, weightedTransfer, guoWilliamsGenerator, starter, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The cyclic orbit columns of `m7 a b` from the starter vector have determinant `(ab - 1)^5 (b^3
    - a^3) cyclic7(ab, a^3 + b^3)`. -/
theorem m7_cyclicDet (a b : K) :
    (guoWilliamsCyclicOrbitColumns (m7 a b) (starter a b)).det =
      (a * b - 1) ^ 5 * (b ^ 3 - a ^ 3) * cyclic7 (a * b) (a ^ 3 + b ^ 3) := by
  rw [orbitColumns_fin_three, Matrix.det_fin_three]
  simp [m7, weightedTransfer, weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator,
    Matrix.mul_apply, Fin.sum_univ_two, starter, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cyclic7]
  ring

/-- The cyclic orbit columns of `m9 a b` from the starter vector have determinant `(ab - 1)^6 (b^3
    - a^3) cyclic9(ab, a^3 + b^3)`. -/
theorem m9_cyclicDet (a b : K) :
    (guoWilliamsCyclicOrbitColumns (m9 a b) (starter a b)).det =
      (a * b - 1) ^ 6 * (b ^ 3 - a ^ 3) * cyclic9 (a * b) (a ^ 3 + b ^ 3) := by
  rw [orbitColumns_fin_three, Matrix.det_fin_three]
  simp [m9, weightedTransfer, weight9, doubledWeight, guoWilliamsGenerator,
    Matrix.mul_apply, Matrix.vecMul, Fin.sum_univ_two, starter, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cyclic9]
  ring

end SymPlGH.Bridge.KowalczykCubic
