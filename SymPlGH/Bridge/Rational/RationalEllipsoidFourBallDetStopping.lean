module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldDetContraction
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedInnerCubeStopping

/-!
# Determinant bound from a radius-two initial ellipsoid

The normalized half-gap region requires a larger initial ellipsoid
than the unit ball. A shape `4 • 1` with one initial completion marker
satisfies the same guarded-step margin and entry hypotheses. Its
initial determinant is `4^n`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- The diagonal-four presentation used by the initial LP geometry
is the same rational shape as four times the identity. -/
theorem rationalEllipsoidFourBall_eq_diagonal (n : ℕ) :
    (4 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) =
      Matrix.diagonal (fun _ : Fin n => (4 : ℚ)) := by
  ext row column
  by_cases h : row = column <;> simp [h]

/-- The real cast of the rational radius-two shape is `4 • 1`. -/
theorem rationalEllipsoidFourBall_cast (n : ℕ) :
    (fun row column : Fin n =>
      (((4 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
        row column : ℝ)) =
      (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext row column
  by_cases h : row = column <;>
    simp [h]

/-- The radius-two start satisfies the guarded fold's shape,
quadratic-margin and entry-growth assumptions at marker count one. -/
theorem rationalEllipsoidFourBall_initial_invariants
    (n : ℕ) :
    let shape : Matrix (Fin n) (Fin n) ℚ :=
      (4 : ℚ) • 1
    Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)) ∧
      (∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ ([()] : List Unit).length) *
            (∑ index : Fin n, vector index ^ 2) ≤
          star vector ⬝ᵥ
            ((fun row column : Fin n =>
              (shape row column : ℝ)) *ᵥ vector)) ∧
      (∀ row column : Fin n,
        |(shape row column : ℝ)| ≤
          (5 : ℝ) ^ ([()] : List Unit).length) := by
  dsimp only
  rw [rationalEllipsoidFourBall_cast]
  constructor
  · exact Matrix.PosDef.one.smul (by norm_num)
  constructor
  · intro vector
    simp only [List.length_singleton, pow_one,
      Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul,
      star_trivial]
    have hsquares :
        0 ≤ ∑ index : Fin n, vector index ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa [dotProduct, pow_two,
      Finset.mul_sum] using
      (show (1 / (6 : ℝ)) *
          (∑ index : Fin n, vector index ^ 2) ≤
          4 * (∑ index : Fin n, vector index ^ 2) by
        nlinarith)
  · intro row column
    by_cases h : row = column
    · subst column
      norm_num
    · simp [h]

/-- From a radius-two initial shape, each physical cut contributes
the same determinant factor as in the identity-start fold. -/
theorem rationalEllipsoidFourBall_fold_det_le
    (n : ℕ) (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let initial : RationalEllipsoidTypedState n :=
      (fun _ => 0, (4 : ℚ) • 1)
    let result :=
      rationalEllipsoidGuardedTypedFold
        initial [()] normals
    Matrix.det
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) ≤
      (1 - 1 / (8 * (n : ℝ))) ^ normals.length *
        (4 : ℝ) ^ n := by
  let initial : RationalEllipsoidTypedState n :=
    (fun _ => 0, (4 : ℚ) • 1)
  obtain ⟨hshape, hmargin, hentry⟩ :=
    rationalEllipsoidFourBall_initial_invariants n
  have hfold :=
    rationalEllipsoidGuardedTypedFold_det_contracts
      initial [()] normals hn hshape hmargin
      hentry hnormals
  have hinitial :
      Matrix.det
          (fun row column : Fin n =>
            (initial.2 row column : ℝ)) =
        (4 : ℝ) ^ n := by
    rw [rationalEllipsoidFourBall_cast]
    simp
  simpa only [initial, hinitial] using hfold

/-- The radius-two start adds exactly `2n` bits to the dyadic
determinant threshold. -/
theorem rationalEllipsoidFourBall_dyadic_factor
    (n E : ℕ) :
    (1 / 2 : ℝ) ^
        (2 * n * E + 2 * n + 1) *
      (4 : ℝ) ^ n =
      (1 / 2 : ℝ) ^ (2 * n * E + 1) := by
  have hexponent :
      2 * n * E + 2 * n + 1 =
        (2 * n * E + 1) + 2 * n := by
    omega
  rw [hexponent, pow_add]
  have htwo :
      (1 / 2 : ℝ) ^ (2 * n) *
        (4 : ℝ) ^ n = 1 := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [mul_assoc, htwo, mul_one]

/-- A fixed inner cube in the final radius-two-start state bounds
the number of nonzero physical cuts. The extra `2n` in the threshold
pays for the initial determinant `4^n`. -/
theorem rationalEllipsoidFourBall_fold_length_lt_of_dyadic_inner_cube
    (n E : ℕ) (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0)
    (boxCenter : Fin n → ℝ) (radius : ℝ)
    (hradius : (1 / 2 : ℝ) ^ E ≤ radius)
    (hcube :
      (rationalEllipsoidGuardedTypedFold
        (fun _ => 0,
          (4 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ))
        [()] normals).ContainsInnerCube
          boxCenter radius) :
    normals.length <
      (8 * n) * (2 * n * E + 2 * n + 1) := by
  let initial : RationalEllipsoidTypedState n :=
    (fun _ => 0, (4 : ℚ) • 1)
  let result :=
    rationalEllipsoidGuardedTypedFold
      initial [()] normals
  obtain ⟨hinitialShape, hinitialMargin, _⟩ :=
    rationalEllipsoidFourBall_initial_invariants n
  have hresultShape :=
    (rationalEllipsoidGuardedTypedFold_shape_invariant
      initial [()] normals hn hinitialShape
      hinitialMargin hnormals).1
  have hradius₀ : 0 ≤ radius :=
    (pow_nonneg (by norm_num) E).trans hradius
  have hdetFloor :
      radius ^ (2 * n) ≤
        Matrix.det
          (fun row column : Fin n =>
            (result.2 row column : ℝ)) :=
    matrix_det_ge_radius_pow_of_inner_cube
      (fun row column : Fin n =>
        (result.2 row column : ℝ))
      hresultShape
      (fun index => (result.1 index : ℝ))
      boxCenter radius hradius₀ hcube
  have hdetUpper :=
    rationalEllipsoidFourBall_fold_det_le
      n normals hn hnormals
  by_contra hlength
  have hcuts :
      (8 * n) * (2 * n * E + 2 * n + 1) ≤
        normals.length := by omega
  have hfactor :=
    ellipsoid_det_contraction_le_two_pow
      n (2 * n * E + 2 * n + 1)
      normals.length hn hcuts
  have hupper :
      Matrix.det
          (fun row column : Fin n =>
            (result.2 row column : ℝ)) ≤
        (1 / 2 : ℝ) ^
            (2 * n * E + 2 * n + 1) *
          (4 : ℝ) ^ n :=
    hdetUpper.trans
      (mul_le_mul_of_nonneg_right hfactor (by positivity))
  have hstrict :
      (1 / 2 : ℝ) ^
          (2 * n * E + 2 * n + 1) *
        (4 : ℝ) ^ n <
          radius ^ (2 * n) := by
    rw [rationalEllipsoidFourBall_dyadic_factor]
    exact ellipsoid_dyadic_radius_pow_threshold
      n E radius hradius
  exact (not_lt_of_ge hdetFloor)
    (hupper.trans_lt hstrict)

end SymPlGH.Bridge
