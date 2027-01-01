module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalInterpolationMatrix
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Exact Lagrange recovery from two-coordinate diagonal samples

Each Lagrange weight is a product of ratios of two-by-two determinants.
The formula takes raw replacement answers and permits either target
coordinate to vanish.
-/

@[expose] public section

namespace SymPlGH.Bridge

open Polynomial

variable {K : Type*} [Field K]

private theorem diagonalCross_ne_zero {x y x' y' : K}
    (hy : y ≠ 0) (hy' : y' ≠ 0) (distinct : x / y ≠ x' / y') :
    x * y' - y * x' ≠ 0 := by
  intro zero
  apply distinct
  apply (div_eq_div_iff hy hy').mpr
  simpa only [mul_comm x' y] using sub_eq_zero.mp zero

private theorem eval_homogenize_diagonal_coefficients {n : ℕ}
    (c : Fin (n + 1) → K) (u v : K) :
    MvPolynomial.eval ![u, v]
        (homogenize (∑ j, C (c j) * X ^ (j : Fin (n + 1)).val) n) =
      guoWilliamsDiagonalHomogeneousValue c u v := by
  simp only [homogenize_finsetSum, homogenize_C_mul, MvPolynomial.eval_sum, map_mul,
    MvPolynomial.eval_C, guoWilliamsDiagonalHomogeneousValue]
  apply Finset.sum_congr rfl
  intro j _
  rw [homogenize_X_pow (Nat.lt_succ_iff.mp j.isLt)]
  simp [mul_assoc]

private theorem eval_homogenize_diagonal_basisDivisor {x y x' y' : K}
    (hy : y ≠ 0) (hy' : y' ≠ 0) (distinct : x / y ≠ x' / y') (u v : K) :
    MvPolynomial.eval ![u, v]
        (homogenize (Lagrange.basisDivisor (x / y) (x' / y')) 1) =
      ((u * y' - v * x') / (x * y' - y * x')) * y := by
  have cross : x * y' - y * x' ≠ 0 := diagonalCross_ne_zero hy hy' distinct
  simp only [Lagrange.basisDivisor, homogenize_C_mul, homogenize_sub,
    homogenize_X (by decide : (1 : ℕ) ≠ 0), Nat.sub_self, pow_zero, mul_one,
    homogenize_C, pow_one, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have denom : x / y - x' / y' = (x * y' - y * x') / (y * y') := by
    field_simp
  rw [denom]
  field_simp [cross]

private theorem eval_homogenize_diagonal_basis {n : ℕ}
    (x y : Fin (n + 1) → K) (hy : ∀ i, y i ≠ 0)
    (distinct : Function.Injective (fun i => x i / y i))
    (i : Fin (n + 1)) (u v : K) :
    MvPolynomial.eval ![u, v]
        (homogenize (Lagrange.basis Finset.univ (fun j => x j / y j) i) n) =
      (∏ j ∈ Finset.univ.erase i,
        (u * y j - v * x j) / (x i * y j - y i * x j)) * y i ^ n := by
  classical
  have size : (Finset.univ.erase i).card = n := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have deg (j : Fin (n + 1)) (hj : j ∈ Finset.univ.erase i) :
      (Lagrange.basisDivisor (x i / y i) (x j / y j)).natDegree ≤ 1 :=
    (Lagrange.natDegree_basisDivisor_of_ne
      (fun h => (Finset.mem_erase.mp hj).1 (distinct h).symm)).le
  have homogeneous := Polynomial.homogenize_finsetProd
    (s := Finset.univ.erase i) (n := fun _ => 1) deg
  simp only [Finset.sum_const, smul_eq_mul, mul_one, size] at homogeneous
  rw [Lagrange.basis, homogeneous, map_prod]
  calc
    _ = ∏ j ∈ Finset.univ.erase i,
        ((u * y j - v * x j) / (x i * y j - y i * x j)) * y i := by
      apply Finset.prod_congr rfl
      intro j hj
      exact eval_homogenize_diagonal_basisDivisor (hy i) (hy j)
        (fun h => (Finset.mem_erase.mp hj).1 (distinct h).symm) u v
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, size]

/-- Direct homogeneous interpolation in degree `n`, using the raw
answers at `n+1` samples with distinct finite projective slopes. -/
theorem guoWilliamsDiagonalHomogeneousValue_eq_lagrange
    {n : ℕ} (c : Fin (n + 1) → K) (x y : Fin (n + 1) → K)
    (hy : ∀ i, y i ≠ 0) (distinct : Function.Injective (fun i => x i / y i))
    (u v : K) :
    guoWilliamsDiagonalHomogeneousValue c u v =
      ∑ i : Fin (n + 1), guoWilliamsDiagonalHomogeneousValue c (x i) (y i) *
        ∏ j ∈ Finset.univ.erase i, (u * y j - v * x j) / (x i * y j - y i * x j) := by
  classical
  let p : K[X] := ∑ j, C (c j) * X ^ (j : Fin (n + 1)).val
  have hdeg : p.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp j.isLt
  have lt_card : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    apply (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hdeg)).trans_lt
    rw [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hp := Lagrange.eq_interpolate distinct.injOn lt_card
  have sample (i : Fin (n + 1)) : guoWilliamsDiagonalHomogeneousValue c (x i) (y i) =
      p.eval (x i / y i) * y i ^ n := by
    rw [← eval_homogenize_diagonal_coefficients c (x i) (y i)]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      Polynomial.eval_homogenize hdeg ![x i, y i] (by simpa using hy i)
  calc
    _ = MvPolynomial.eval ![u, v] (p.homogenize n) :=
      (eval_homogenize_diagonal_coefficients c u v).symm
    _ = ∑ i : Fin (n + 1), p.eval (x i / y i) *
        ((∏ j ∈ Finset.univ.erase i, (u * y j - v * x j) / (x i * y j - y i * x j))
          * y i ^ n) := by
      conv_lhs => rw [hp]
      simp only [Lagrange.interpolate_apply, homogenize_finsetSum, homogenize_C_mul,
        MvPolynomial.eval_sum, map_mul, MvPolynomial.eval_C]
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_homogenize_diagonal_basis x y hy distinct]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sample]
      ring

end SymPlGH.Bridge
