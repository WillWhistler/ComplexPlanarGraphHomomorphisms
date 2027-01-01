module

public import SymPlGH.Problem.CubePolynomialFrame
public import SymPlGH.Problem.BridgeTieCharacter
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ising tensor inverses and the minus-one obstruction

The inverse over a field uses the factors with negated parameters
and the product of the two-by-two determinants. A parameter
equal to minus one negates an entire column when its bit is
flipped, which an everywhere nonzero constant sum cannot allow.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K] {d : ℕ}

/-- Summing the cube coordinate product over its second point gives `∏ i, (1 + a i)`. -/
theorem cubeCoordinateProduct_sum_right (a : Fin d → K) (x : Cube d) :
    (∑ y, cubeCoordinateProduct a x y) = ∏ i, (1 + a i) := by
  unfold cubeCoordinateProduct
  rw [← Fintype.prod_sum (fun (i : Fin d) (b : Bool) => if x i = b then (1 : K) else a i)]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp [add_comm]

private theorem twoState_kernel_mul_neg (a : K) (x y : Bool) :
    (∑ z : Bool, (if x=z then 1 else a) * (if z=y then 1 else -a)) =
      if x=y then 1 - a^2 else 0 := by
  cases x <;> cases y <;> simp <;> ring

/-- The coordinate product matrix times its negated version is `∏ (1 - a i ^ 2)` times the
    identity. -/
theorem cubeCoordinateProduct_mul_neg (a : Fin d → K) :
    Matrix.of (cubeCoordinateProduct a) * Matrix.of (cubeCoordinateProduct (fun i => -a i)) =
      (∏ i, (1 - a i ^ 2)) • (1 : Matrix (Cube d) (Cube d) K) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply, cubeCoordinateProduct, ← Finset.prod_mul_distrib,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [← Fintype.prod_sum (fun (i : Fin d) (z : Bool) =>
    (if x i = z then 1 else a i) * (if z = y i then 1 else -a i))]
  simp_rw [twoState_kernel_mul_neg, Fintype.prod_ite_zero]
  by_cases equal : x = y
  · subst y
    simp
  · have someDifferent : ¬ ∀ i, x i = y i := fun h => equal (funext h)
    simp [equal, someDifferent]

/-- The coordinate product matrix is invertible when no coordinate squares to one. -/
theorem cubeCoordinateProduct_matrix_isUnit (a : Fin d → K)
    (regular : ∀ i, a i ^ 2 ≠ 1) : IsUnit (Matrix.of (cubeCoordinateProduct a)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  let detProduct := ∏ i : Fin d, (1 - a i ^ 2)
  have nonzero : detProduct ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (regular i).symm
  apply Matrix.det_ne_zero_of_right_inverse
    (B := detProduct⁻¹ • Matrix.of (cubeCoordinateProduct (fun i => -a i)))
  rw [Matrix.mul_smul, cubeCoordinateProduct_mul_neg, ← show detProduct = ∏ i : Fin d, (1 - a i ^ 2) from rfl,
    smul_smul, inv_mul_cancel₀ nonzero, one_smul]

/-- Flipping a coordinate of the second argument negates the coordinate product. -/
theorem cubeCoordinateProduct_neg_of_flip (a : Fin d → K) (x y : Cube d)
    (i : Fin d) (minus : a i = -1) :
    cubeCoordinateProduct a x (cubeFlip y i) = -cubeCoordinateProduct a x y := by
  unfold cubeCoordinateProduct
  calc
    _ = ∏ j : Fin d, (if j = i then -1 else 1) * (if x j = y j then 1 else a j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases eq : j = i
      · subst j
        rw [cubeFlip_at, minus]
        cases x i <;> cases y i <;> simp
      · rw [cubeFlip_away _ _ _ eq]
        simp [eq]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ ne
        simp [ne]
      · simp

/-- With constant columns the Ising parameter is not `-1`. -/
theorem isingParameter_ne_neg_one_of_constant_columns [CharZero K]
    {L : Type} [Fintype L] (a : Fin d → K) (site : L → Cube d) (c : K) (nonzero : c ≠ 0)
    (w : L → K) (columns : ∀ y : Cube d, (∑ i, w i * cubeCoordinateProduct a (site i) y) = c) :
    ∀ j, a j ≠ -1 := by
  intro j negative
  let y : Cube d := fun _ => false
  have opposite := columns (cubeFlip y j)
  simp only [cubeCoordinateProduct_neg_of_flip a _ y j negative, mul_neg, Finset.sum_neg_distrib,
    columns y] at opposite
  have zero : c + c = 0 := (eq_neg_iff_add_eq_zero.mp opposite.symm)
  rw [← two_mul] at zero
  exact nonzero ((mul_eq_zero.mp zero).resolve_left two_ne_zero)

end SymPlGH.TwoSorted
