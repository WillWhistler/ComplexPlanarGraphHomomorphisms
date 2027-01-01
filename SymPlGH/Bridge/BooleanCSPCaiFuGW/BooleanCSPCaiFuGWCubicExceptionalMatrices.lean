module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicOrbitMatrices
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13Spectrum

/-!
# Symmetric cores for cubic Gadgets 14, 15 and 16

Gadget 14 has a direct generator alongside the wrapped parallel pair.
Gadget 15 replaces the parallel pair by the diagonal loop path.
Gadget 16 puts the loop diagonal and the parallel pair in series.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open KowalczykQuartic (doubledWeight)
open scoped Matrix

variable {K : Type} [Field K]

/-- The symmetric core matrix of Gadget 14. -/
def core14 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => guoWilliamsGenerator a b i j * weight9 a b i j

/-- The symmetric core matrix of Gadget 15. -/
def core15 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => guoWilliamsGenerator a b i j * weight7 a b i j

/-- The symmetric core matrix of Gadget 16. -/
def core16 (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  diagonal7 a b * guoWilliamsGenerator a b * doubledWeight a b

/-- The core matrix `core14` is symmetric. -/
theorem core14_symm (a b : K) : (core14 a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core14, weight9, doubledWeight, guoWilliamsGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- The core matrix `core15` is symmetric. -/
theorem core15_symm (a b : K) : (core15 a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core15, weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The core matrix `core16` is symmetric. -/
theorem core16_symm (a b : K) : (core16 a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core16, diagonal7, guoWilliamsDiagonal, doubledWeight, guoWilliamsGenerator,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- The matrix of Gadget 14: the generator times its core. -/
def m14 (a b : K) := guoWilliamsGenerator a b * core14 a b
/-- The matrix of Gadget 15: the generator times its core. -/
def m15 (a b : K) := guoWilliamsGenerator a b * core15 a b
/-- The matrix of Gadget 16: the generator times its core. -/
def m16 (a b : K) := guoWilliamsGenerator a b * core16 a b

/-- The core matrix `core14` commutes with ring maps into `ℂ`. -/
theorem core14_map (embed : K →+* ℂ) (a b : K) :
    (core14 a b).map embed = core14 (embed a) (embed b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core14, weight9, doubledWeight, guoWilliamsGenerator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The core matrix `core15` commutes with ring maps into `ℂ`. -/
theorem core15_map (embed : K →+* ℂ) (a b : K) :
    (core15 a b).map embed = core15 (embed a) (embed b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core15, weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The core matrix `core16` commutes with ring maps into `ℂ`. -/
theorem core16_map (embed : K →+* ℂ) (a b : K) :
    (core16 a b).map embed = core16 (embed a) (embed b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core16, diagonal7, guoWilliamsDiagonal, doubledWeight, guoWilliamsGenerator,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The polynomial `(y + 2)² - 4 (x - 1)² (x + 1)`. -/
def repeatedRootEquation (x y : K) : K := (y + 2) ^ 2 - 4 * ((x - 1) ^ 2 * (x + 1))
/-- The polynomial `x³ + 2x² + x + 2y`. -/
def det13Factor (x y : K) : K := x ^ 3 + 2 * x ^ 2 + x + 2 * y
/-- The polynomial `x³ + 4x² + 2y - 1`. -/
def det14Factor (x y : K) : K := x ^ 3 + 4 * x ^ 2 + 2 * y - 1

/-- With `x = ab` and `y = a³ + b³`, the trace of `m14 a b` is `2x(x - 1)² + R(x, y) + 2(x - 1)²`,
    where `R` is the repeated root equation. -/
theorem m14_trace (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    (m14 a b).trace = 2 * x * (x - 1) ^ 2 + repeatedRootEquation x y + 2 * (x - 1) ^ 2 := by
  dsimp only
  simp [m14, core14, repeatedRootEquation, weight9, doubledWeight, guoWilliamsGenerator, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]
  ring

/-- With `x = ab` and `y = a³ + b³`, the determinant of `m14 a b` is `(x - 1)³ det14Factor(x, y) +
    (x - 1)² R(x, y)`, where `R` is the repeated root equation. -/
theorem m14_det (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    (m14 a b).det = (x - 1) ^ 3 * det14Factor x y + (x - 1) ^ 2 * repeatedRootEquation x y := by
  dsimp only
  simp [m14, core14, det14Factor, repeatedRootEquation, weight9, doubledWeight, guoWilliamsGenerator, Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]
  ring

/-- With `x = ab` and `y = a³ + b³`, the trace of `m15 a b` is `-2x³ + 2x² + xy + 4x + y² + 3y`. -/
theorem m15_trace (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    (m15 a b).trace = -2 * x ^ 3 + 2 * x ^ 2 + x * y + 4 * x + y ^ 2 + 3 * y := by
  dsimp only
  simp [m15, core15, weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator, Matrix.trace_fin_two,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- The transfer matrices `m16` and `m15` have the same trace. -/
theorem m16_trace (a b : K) : (m16 a b).trace = (m15 a b).trace := by
  simp [m16, core16, m15, core15, weight7, diagonal7, guoWilliamsDiagonal, doubledWeight,
    guoWilliamsGenerator, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- With `x = ab` and `y = a³ + b³`, the determinant of `m15 a b` is `(x - 1)³ (x + 4)(x² + x + y)
    + (x - 1)² R(x, y)`, where `R` is the repeated root equation. -/
theorem m15_det (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    (m15 a b).det = (x - 1) ^ 3 * (x + 4) * (x ^ 2 + x + y) + (x - 1) ^ 2 * repeatedRootEquation x y := by
  dsimp only
  simp [m15, core15, repeatedRootEquation, weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator, Matrix.det_fin_two,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- With `x = ab` and `y = a³ + b³`, the determinant of `m16 a b` is `(x - 1)³ (x + 1)(x² + x +
    y)`. -/
theorem m16_det (a b : K) :
    let x := a * b
    let y := a ^ 3 + b ^ 3
    (m16 a b).det = (x - 1) ^ 3 * (x + 1) * (x ^ 2 + x + y) := by
  dsimp only
  simp [m16, core16, diagonal7, guoWilliamsDiagonal, doubledWeight, guoWilliamsGenerator, Matrix.det_fin_two,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

end SymPlGH.Bridge.KowalczykCubic
