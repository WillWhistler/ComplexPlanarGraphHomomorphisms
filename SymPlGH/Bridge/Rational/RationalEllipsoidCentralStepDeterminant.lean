module

public import SymPlGH.Core.Matrix.MatrixRankOneDeterminant
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepRawMargin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Determinant of the rational central-cut shape

The matrix calculated before dyadic rounding has an exact determinant
factor. This is the algebraic part of the ellipsoid volume estimate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- The unrounded rational central-cut matrix has the rank-one
determinant factor obtained from its actual update formula. -/
theorem rationalEllipsoidCentralStep_raw_det
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hquadratic :
      normal ⬝ᵥ (shape *ᵥ normal) ≠ 0) :
    let image := shape *ᵥ normal
    let quadratic : ℚ := normal ⬝ᵥ image
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    let raw : Matrix (Fin n) (Fin n) ℚ :=
      fun row column =>
        factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column)
    raw.det =
      factor ^ n * shape.det *
        (1 - 2 / (dimension + 1)) := by
  dsimp only
  let image := shape *ᵥ normal
  let quadratic : ℚ := normal ⬝ᵥ image
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  let coefficient : ℚ :=
    2 / ((dimension + 1) * quadratic)
  have hdimension : dimension + 1 ≠ 0 := by
    dsimp [dimension]
    positivity
  have hq : quadratic ≠ 0 := by
    simpa [quadratic, image] using hquadratic
  have hmatrix :
      (fun row column : Fin n =>
        factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column)) =
        factor •
          (shape - coefficient •
            vecMulVec image image) := by
    ext row column
    simp [coefficient, Matrix.vecMulVec_apply,
      Matrix.smul_apply]
    ring_nf
    simp
  rw [hmatrix, matrix_det_scaled_sub_rankOne]
  have hcancel :
      coefficient * quadratic =
        2 / (dimension + 1) := by
    dsimp [coefficient]
    field_simp [hdimension, hq]
  rw [hcancel]

/-- The exact unrounded rational shape has a dimension-uniform
determinant decrease when the input determinant is positive. -/
theorem rationalEllipsoidCentralStep_raw_det_le_gap
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hn : 2 ≤ n)
    (hquadratic :
      normal ⬝ᵥ (shape *ᵥ normal) ≠ 0)
    (hdet : 0 < shape.det) :
    let image := shape *ᵥ normal
    let quadratic : ℚ := normal ⬝ᵥ image
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    let raw : Matrix (Fin n) (Fin n) ℚ :=
      fun row column =>
        factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column)
    raw.det ≤
      (1 - 1 / (4 * dimension)) * shape.det := by
  dsimp only
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  have hfactorReal :
      ((factor ^ n *
        (1 - 2 / (dimension + 1)) : ℚ) : ℝ) ≤
          1 - 1 / (4 * (n : ℝ)) := by
    simpa [factor, dimension] using
      matrix_central_cut_det_factor_le_gap hn
  have hfactor :
      factor ^ n *
        (1 - 2 / (dimension + 1)) ≤
          1 - 1 / (4 * dimension) := by
    have hcast :
        ((factor ^ n *
          (1 - 2 / (dimension + 1)) : ℚ) : ℝ) ≤
          ((1 - 1 / (4 * dimension) : ℚ) : ℝ) := by
      simpa [dimension] using hfactorReal
    exact_mod_cast hcast
  rw [rationalEllipsoidCentralStep_raw_det shape normal hquadratic]
  nlinarith [mul_le_mul_of_nonneg_right hfactor (le_of_lt hdet)]

/-- The quantitative gap implies strict contraction. -/
theorem rationalEllipsoidCentralStep_raw_det_lt
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hn : 2 ≤ n)
    (hquadratic :
      normal ⬝ᵥ (shape *ᵥ normal) ≠ 0)
    (hdet : 0 < shape.det) :
    let image := shape *ᵥ normal
    let quadratic : ℚ := normal ⬝ᵥ image
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    let raw : Matrix (Fin n) (Fin n) ℚ :=
      fun row column =>
        factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column)
    raw.det < shape.det := by
  have hgap := rationalEllipsoidCentralStep_raw_det_le_gap
    shape normal hn hquadratic hdet
  have hd : (0 : ℚ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hgapPos : 0 < 1 / (4 * (n : ℚ)) := by positivity
  dsimp only at hgap ⊢
  nlinarith [mul_pos hgapPos hdet]

/-- Positive definiteness and a nonzero cut supply the two hypotheses
of the quantitative exact determinant decrease. -/
theorem rationalEllipsoidCentralStep_raw_det_le_gap_of_posDef
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0) :
    let image := shape *ᵥ normal
    let quadratic : ℚ := normal ⬝ᵥ image
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    let raw : Matrix (Fin n) (Fin n) ℚ :=
      fun row column =>
        factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column)
    raw.det ≤
      (1 - 1 / (4 * dimension)) * shape.det := by
  have hqPos :=
    rationalQuadraticFormProgram_pos
      shape normal hshape hnormal
  rw [rationalQuadraticFormProgram_finite] at hqPos
  have hq :
      normal ⬝ᵥ (shape *ᵥ normal) ≠ 0 := by
    have : 0 < normal ⬝ᵥ (shape *ᵥ normal) := by
      simpa [dotProduct] using hqPos
    exact ne_of_gt this
  have hdetReal : 0 < (shape.det : ℝ) := by
    rw [Rat.cast_det]
    change 0 < Matrix.det
      (fun row column : Fin n =>
        (shape row column : ℝ))
    exact hshape.det_pos
  have hdet : 0 < shape.det := by
    exact_mod_cast hdetReal
  exact rationalEllipsoidCentralStep_raw_det_le_gap
    shape normal hn hq hdet

/-- The positive-definite raw shape strictly contracts its determinant. -/
theorem rationalEllipsoidCentralStep_raw_det_lt_of_posDef
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0) :
    let image := shape *ᵥ normal
    let quadratic : ℚ := normal ⬝ᵥ image
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    let raw : Matrix (Fin n) (Fin n) ℚ :=
      fun row column =>
        factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column)
    raw.det < shape.det := by
  have hgap := rationalEllipsoidCentralStep_raw_det_le_gap_of_posDef
    shape normal hn hshape hnormal
  have hdetReal : 0 < (shape.det : ℝ) := by
    rw [Rat.cast_det]
    change 0 < Matrix.det
      (fun row column : Fin n =>
        (shape row column : ℝ))
    exact hshape.det_pos
  have hdet : 0 < shape.det := by
    exact_mod_cast hdetReal
  have hd : (0 : ℚ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hgapPos : 0 < 1 / (4 * (n : ℚ)) := by positivity
  dsimp only at hgap ⊢
  nlinarith [mul_pos hgapPos hdet]

end SymPlGH.Bridge
