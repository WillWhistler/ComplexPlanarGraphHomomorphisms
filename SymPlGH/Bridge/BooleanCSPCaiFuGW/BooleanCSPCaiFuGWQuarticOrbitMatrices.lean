module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticOrbitPolynomials
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCyclicProjectiveOrbit
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourLoopFactors
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Three-coordinate transfer matrices for the real quartic case

Each paired transfer adds a generator on both leading ports.
The bottom weight is a doubled edge in M₁, a direct edge times
a capped path in M₄, and a chain of three doubled edges in M₅.
Their characteristic coefficients and starter determinants give
the exact polynomials used in the Chapter 4 selection test.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix
open Polynomial

section CharacteristicCoefficients

variable {R : Type*} [CommRing R]

/-- The coefficient `-tr A` of the characteristic polynomial of a `3 × 3` matrix. -/
def guoWilliamsCubicQuadraticCoefficient (A : Matrix (Fin 3) (Fin 3) R) : R :=
  -(A 0 0 + A 1 1 + A 2 2)

/-- The sum of the principal `2 × 2` minors of a `3 × 3` matrix. -/
def guoWilliamsCubicLinearCoefficient (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)

/-- The coefficient `-det A` of the characteristic polynomial of a `3 × 3` matrix. -/
def guoWilliamsCubicConstantCoefficient (A : Matrix (Fin 3) (Fin 3) R) : R := -A.det

/-- The characteristic polynomial of a `3 × 3` matrix `A` is `X ^ 3 + q X ^ 2 + l X + c`, where
    `q`, `l` and `c` are its quadratic, linear and constant Guo–Williams coefficients. -/
theorem guoWilliamsCubicCharpoly_expanded (A : Matrix (Fin 3) (Fin 3) R) :
    A.charpoly = X ^ 3 + C (guoWilliamsCubicQuadraticCoefficient A) * X ^ 2 +
      C (guoWilliamsCubicLinearCoefficient A) * X + C (guoWilliamsCubicConstantCoefficient A) := by
  unfold Matrix.charpoly guoWilliamsCubicQuadraticCoefficient guoWilliamsCubicLinearCoefficient
    guoWilliamsCubicConstantCoefficient
  rw [Matrix.det_fin_three, Matrix.det_fin_three A]
  simp [map_add, map_mul, map_neg, map_sub]
  ring

/-- The coefficients of degree `2`, `1` and `0` of the characteristic polynomial of a
    three-by-three matrix are its cubic quadratic, linear and constant coefficients. -/
theorem guoWilliamsCubicCharpoly_coefficients (A : Matrix (Fin 3) (Fin 3) R) :
    A.charpoly.coeff 2 = guoWilliamsCubicQuadraticCoefficient A ∧
      A.charpoly.coeff 1 = guoWilliamsCubicLinearCoefficient A ∧
      A.charpoly.coeff 0 = guoWilliamsCubicConstantCoefficient A := by
  rw [guoWilliamsCubicCharpoly_expanded]
  simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

end CharacteristicCoefficients

namespace KowalczykQuartic

variable {K : Type} [Field K]

/-- A symmetric bottom table followed by one generator on each leading port. -/
def weightedTransfer (a b : K) (weight : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 3) (Fin 3) K :=
  !![a ^ 2 * weight 0 0, 2 * a * weight 0 1, weight 1 1;
     a * weight 0 0, (a * b + 1) * weight 0 1, b * weight 1 1;
     weight 0 0, 2 * b * weight 0 1, b ^ 2 * weight 1 1]

/-- The entrywise square of the generator. -/
def doubledWeight (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => guoWilliamsGenerator a b i j ^ 2

/-- The weight matrix of the fourth transfer. -/
def m4Weight (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  let G := guoWilliamsGenerator a b
  let cap := G * guoWilliamsDiagonal (a ^ 3 + b) (a + b ^ 3) * G
  fun i j => G i j * cap i j

/-- The weight matrix of the fifth transfer: the cube of the doubled weight. -/
def m5Weight (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  let H := doubledWeight a b
  H * H * H

/-- The weighted transfer matrix of the doubled weight. -/
def m1 (a b : K) := weightedTransfer a b (doubledWeight a b)
/-- The weighted transfer matrix of the fourth transfer. -/
def m4 (a b : K) := weightedTransfer a b (m4Weight a b)
/-- The weighted transfer matrix of the fifth transfer. -/
def m5 (a b : K) := weightedTransfer a b (m5Weight a b)
/-- The starting vector `(a, 1, b)`. -/
def starter (a b : K) : Fin 3 → K := ![a, 1, b]

/-- With `x = ab` and `y = a⁴ + b⁴`, the quadratic, linear and constant characteristic coefficients
    of `m1 a b` are `b1 x y`, `(x - 1) c1 x y` and `(x - 1)³` times `d1`. -/
theorem m1_coefficients (a b : K) :
    let x := a * b
    let y := a ^ 4 + b ^ 4
    guoWilliamsCubicQuadraticCoefficient (m1 a b) = b1 x y ∧
      guoWilliamsCubicLinearCoefficient (m1 a b) = (x - 1) * c1 x y ∧
      guoWilliamsCubicConstantCoefficient (m1 a b) = (x - 1) ^ 3 * d1 x := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [guoWilliamsCubicQuadraticCoefficient, guoWilliamsCubicLinearCoefficient,
      guoWilliamsCubicConstantCoefficient, Matrix.det_fin_three, m1, weightedTransfer,
      doubledWeight, guoWilliamsGenerator, b1, c1, d1] <;> ring

/-- With `x = ab` and `y = a⁴ + b⁴`, the quadratic, linear and constant coefficients of the
    Guo–Williams cubic of the quartic transfer `M₄` are `b4 x y`, `(x - 1) c4 x y` and `(x - 1)³ d4
    x y`. -/
theorem m4_coefficients (a b : K) :
    let x := a * b
    let y := a ^ 4 + b ^ 4
    guoWilliamsCubicQuadraticCoefficient (m4 a b) = b4 x y ∧
      guoWilliamsCubicLinearCoefficient (m4 a b) = (x - 1) * c4 x y ∧
      guoWilliamsCubicConstantCoefficient (m4 a b) = (x - 1) ^ 3 * d4 x y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [guoWilliamsCubicQuadraticCoefficient, guoWilliamsCubicLinearCoefficient,
      guoWilliamsCubicConstantCoefficient, Matrix.det_fin_three, m4, weightedTransfer,
      m4Weight, guoWilliamsGenerator, guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two,
      b4, c4, d4] <;> ring

/-- With `x = ab` and `y = a⁴ + b⁴`, the quadratic, linear and constant characteristic coefficients
    of `m5 a b` are `b5 x y`, `(x - 1) c5 x y` and `(x - 1)³` times `d5`. -/
theorem m5_coefficients (a b : K) :
    let x := a * b
    let y := a ^ 4 + b ^ 4
    guoWilliamsCubicQuadraticCoefficient (m5 a b) = b5 x y ∧
      guoWilliamsCubicLinearCoefficient (m5 a b) = (x - 1) * c5 x y ∧
      guoWilliamsCubicConstantCoefficient (m5 a b) = (x - 1) ^ 3 * d5 x y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [guoWilliamsCubicQuadraticCoefficient, guoWilliamsCubicLinearCoefficient,
      guoWilliamsCubicConstantCoefficient, Matrix.det_fin_three, m5, weightedTransfer,
      m5Weight, doubledWeight, guoWilliamsGenerator, Matrix.mul_apply, Fin.sum_univ_two,
      b5, c5, d5] <;> ring

/-- For a `3 × 3` matrix `A` and a vector `v`, the cyclic orbit matrix has columns `v`, `A v` and
    `A (A v)`. -/
theorem orbitColumns_fin_three (A : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) :
    guoWilliamsCyclicOrbitColumns A v =
      Matrix.of (fun i => ![v i, (A *ᵥ v) i, (A *ᵥ (A *ᵥ v)) i]) := by
  ext i j
  fin_cases j <;> simp [guoWilliamsCyclicOrbitColumns, pow_two, Matrix.mulVec_mulVec]

/-- The cyclic orbit matrix of `m1 a b` from the starter vector has determinant `-(a ^ 4 - b ^ 4) *
    (a * b - 1) ^ 4 * (a * b + 1)`. -/
theorem m1_cyclicDet (a b : K) :
    (guoWilliamsCyclicOrbitColumns (m1 a b) (starter a b)).det =
      -(a ^ 4 - b ^ 4) * (a * b - 1) ^ 4 * (a * b + 1) := by
  rw [orbitColumns_fin_three, Matrix.det_fin_three]
  simp [m1, weightedTransfer, doubledWeight, guoWilliamsGenerator, starter, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

/-- The cyclic orbit determinant of the quartic transfer `M₄` at the starter vector is `-(a⁴ -
    b⁴)(ab - 1)⁴ · cyclic4(ab, a⁴ + b⁴)`. -/
theorem m4_cyclicDet (a b : K) :
    (guoWilliamsCyclicOrbitColumns (m4 a b) (starter a b)).det =
      -(a ^ 4 - b ^ 4) * (a * b - 1) ^ 4 * cyclic4 (a * b) (a ^ 4 + b ^ 4) := by
  rw [orbitColumns_fin_three, Matrix.det_fin_three]
  simp [m4, weightedTransfer, m4Weight, guoWilliamsGenerator, guoWilliamsDiagonal,
    Matrix.mul_apply, Fin.sum_univ_two, starter, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cyclic4]
  ring

/-- The cyclic orbit matrix of `m5 a b` from the starter vector has determinant `-(a ^ 4 - b ^ 4) *
    (a * b - 1) ^ 6 * (a * b + 1) ^ 3 * (a ^ 4 + b ^ 4 + 2)`. -/
theorem m5_cyclicDet (a b : K) :
    (guoWilliamsCyclicOrbitColumns (m5 a b) (starter a b)).det =
      -(a ^ 4 - b ^ 4) * (a * b - 1) ^ 6 * (a * b + 1) ^ 3 * (a ^ 4 + b ^ 4 + 2) := by
  rw [orbitColumns_fin_three, Matrix.det_fin_three]
  simp [m5, weightedTransfer, m5Weight, doubledWeight, guoWilliamsGenerator,
    Matrix.mul_apply, Fin.sum_univ_two, starter, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

end KowalczykQuartic

end SymPlGH.Bridge
