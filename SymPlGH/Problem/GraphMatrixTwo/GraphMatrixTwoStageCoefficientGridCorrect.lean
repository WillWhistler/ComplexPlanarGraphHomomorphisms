module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoStageCoefficientGridProgram
public import Mathlib.Tactic

/-!
# Exact two-stage coefficient extraction

The physical machine interpolates each inner row, divides its
coefficient at degree `d` by `theta^(k*d)`, interpolates the resulting
outer row, and sums the outer constant coefficients. This module
identifies its output on complete rectangular samples.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open Polynomial

/-- A polynomial from a finite ascending coefficient family. -/
noncomputable def finiteRationalCoefficientPolynomial {count : ℕ}
    (coefficients : Fin count → ℚ) : Polynomial ℚ :=
  ∑ index : Fin count,
    Polynomial.C (coefficients index) * Polynomial.X ^ index.val

/-- The polynomial with `count` given coefficients has degree below `count`. -/
theorem finiteRationalCoefficientPolynomial_degree_lt {count : ℕ}
    (coefficients : Fin count → ℚ) :
    (finiteRationalCoefficientPolynomial coefficients).degree < count := by
  unfold finiteRationalCoefficientPolynomial
  apply lt_of_le_of_lt
    (Polynomial.degree_sum_le Finset.univ
      (fun index : Fin count =>
        Polynomial.C (coefficients index) *
          Polynomial.X ^ index.val))
  apply (Finset.sup_lt_iff (by simp :
    (⊥ : WithBot ℕ) < (count : WithBot ℕ))).2
  intro index _
  exact (Polynomial.degree_C_mul_X_pow_le index.val
    (coefficients index)).trans_lt
      (WithBot.coe_lt_coe.mpr index.isLt)

/-- Evaluating the coefficient polynomial gives the sum of the coefficients times powers of the
    point. -/
theorem finiteRationalCoefficientPolynomial_eval {count : ℕ}
    (coefficients : Fin count → ℚ) (point : ℚ) :
    (finiteRationalCoefficientPolynomial coefficients).eval point =
      ∑ index : Fin count,
        coefficients index * point ^ index.val := by
  simp [finiteRationalCoefficientPolynomial,
    Polynomial.eval_finsetSum]

/-- The coefficient polynomial has the given coefficients. -/
theorem finiteRationalCoefficientPolynomial_coeff {count : ℕ}
    (coefficients : Fin count → ℚ) (index : Fin count) :
    (finiteRationalCoefficientPolynomial coefficients).coeff
        index.val = coefficients index := by
  simp [finiteRationalCoefficientPolynomial, Fin.val_inj]

/-- Exact recovery on a complete grid whose inner row at outer
position `k` has coefficient `theta^(k*d)` times the evaluation of
the outer degree-`d` polynomial. -/
theorem twoStageCoefficientGridProgram_correct
    (theta : ℚ) (htheta : theta ≠ 0)
    (leftNodes rightNodes : List ℚ)
    (hleft : leftNodes.Nodup) (hright : rightNodes.Nodup)
    (hleftPositive : 0 < leftNodes.length)
    (coefficients : Fin rightNodes.length →
      Fin leftNodes.length → ℚ) :
    (twoStageCoefficientGridProgram theta).run
      (leftNodes, rightNodes,
        List.ofFn fun k : Fin leftNodes.length =>
          List.ofFn fun t : Fin rightNodes.length =>
            ∑ d : Fin rightNodes.length,
              theta ^ (k.val * d.val) *
                (∑ h : Fin leftNodes.length,
                  coefficients d h *
                    (leftNodes.get k) ^ h.val) *
                  (rightNodes.get t) ^ d.val) =
      ∑ d : Fin rightNodes.length,
        coefficients d ⟨0, hleftPositive⟩ := by
  let outer (d : Fin rightNodes.length) : Polynomial ℚ :=
    finiteRationalCoefficientPolynomial (coefficients d)
  let inner (k : Fin leftNodes.length) : Polynomial ℚ :=
    finiteRationalCoefficientPolynomial
      (fun d : Fin rightNodes.length =>
        theta ^ (k.val * d.val) *
          (outer d).eval (leftNodes.get k))
  have hsamples (k : Fin leftNodes.length) :
      (List.ofFn fun t : Fin rightNodes.length =>
        ∑ d : Fin rightNodes.length,
          theta ^ (k.val * d.val) *
            (∑ h : Fin leftNodes.length,
              coefficients d h *
                (leftNodes.get k) ^ h.val) *
              (rightNodes.get t) ^ d.val) =
      List.ofFn fun t : Fin rightNodes.length =>
        (inner k).eval (rightNodes.get t) := by
    apply List.ofFn_inj.mpr
    funext t
    rw [finiteRationalCoefficientPolynomial_eval]
    apply Finset.sum_congr rfl
    intro d _
    rw [finiteRationalCoefficientPolynomial_eval]
  have hcoefficientRows :
      ((List.ofFn fun k : Fin leftNodes.length =>
        List.ofFn fun t : Fin rightNodes.length =>
          ∑ d : Fin rightNodes.length,
            theta ^ (k.val * d.val) *
              (∑ h : Fin leftNodes.length,
                coefficients d h *
                  (leftNodes.get k) ^ h.val) *
                (rightNodes.get t) ^ d.val).map fun row =>
          rationalGridCoefficientsProgram.run
            (rightNodes, row)) =
        List.ofFn fun k : Fin leftNodes.length =>
          List.ofFn fun d : Fin rightNodes.length =>
            theta ^ (k.val * d.val) *
              (outer d).eval (leftNodes.get k) := by
    rw [List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext k
    simp only [Function.comp_apply]
    rw [hsamples k]
    rw [rationalGridCoefficientsProgram_correct
      rightNodes (inner k) hright
      (finiteRationalCoefficientPolynomial_degree_lt _)]
    apply List.ofFn_inj.mpr
    funext d
    exact finiteRationalCoefficientPolynomial_coeff _ d
  rw [twoStageCoefficientGridProgram_run, hcoefficientRows]
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro d _
  have hcorrected :
      ((List.ofFn fun k : Fin leftNodes.length =>
        List.ofFn fun e : Fin rightNodes.length =>
          theta ^ (k.val * e.val) *
            (outer e).eval (leftNodes.get k)).mapIdx
        fun k row =>
          row[d.val]?.getD 0 /
            theta ^ (min k leftNodes.length * d.val)) =
      List.ofFn fun k : Fin leftNodes.length =>
        (outer d).eval (leftNodes.get k) := by
    rw [List.mapIdx_eq_ofFn]
    simp only [List.length_ofFn]
    apply List.ofFn_inj.mpr
    funext k
    simp only [List.get_ofFn]
    simp [pow_ne_zero _ htheta]
  rw [hcorrected]
  have hzero : 0 < leftNodes.length := hleftPositive
  rw [rationalLagrangeCoefficientProgram_correct
    leftNodes (outer d) hleft
    (finiteRationalCoefficientPolynomial_degree_lt _)
    ⟨0, hzero⟩]
  exact finiteRationalCoefficientPolynomial_coeff _ _

/-- The same result for physical node lists whose values are the
ordered power nodes `y^k` and `x^t`. Stating the node law pointwise
keeps the theorem usable for any costed printer of those rows. -/
theorem twoStageCoefficientGridProgram_powerNodes_correct
    (theta x y : ℚ) (htheta : theta ≠ 0)
    (leftNodes rightNodes : List ℚ)
    (hleft : leftNodes.Nodup) (hright : rightNodes.Nodup)
    (hleftPositive : 0 < leftNodes.length)
    (houterNode : ∀ k : Fin leftNodes.length,
      leftNodes.get k = y ^ k.val)
    (hinnerNode : ∀ t : Fin rightNodes.length,
      rightNodes.get t = x ^ t.val)
    (coefficients : Fin rightNodes.length →
      Fin leftNodes.length → ℚ) :
    (twoStageCoefficientGridProgram theta).run
      (leftNodes, rightNodes,
        List.ofFn fun k : Fin leftNodes.length =>
          List.ofFn fun t : Fin rightNodes.length =>
            ∑ d : Fin rightNodes.length,
              theta ^ (k.val * d.val) *
                (∑ h : Fin leftNodes.length,
                  coefficients d h * (y ^ k.val) ^ h.val) *
                  (x ^ t.val) ^ d.val) =
      ∑ d : Fin rightNodes.length,
        coefficients d ⟨0, hleftPositive⟩ := by
  simpa only [houterNode, hinnerNode] using
    (twoStageCoefficientGridProgram_correct theta htheta
      leftNodes rightNodes hleft hright hleftPositive coefficients)

end SymPlGH.Problem.GraphMatrix
