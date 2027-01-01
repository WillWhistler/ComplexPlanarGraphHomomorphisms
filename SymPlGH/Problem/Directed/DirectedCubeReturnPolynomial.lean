module

public import SymPlGH.Problem.Directed.DirectedCubePathPolynomial
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The squared return of a directed cube path

The four parallel paths multiply the polynomials of the forward and
reverse traversals and their coefficientwise conjugates. At real
parameters the value is the squared modulus of the forward and reverse
product. The first possible order is four times the direct distance.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

namespace Polynomial

private theorem order_of_first_nonzero (p : Polynomial ℂ) (n : ℕ)
    (before : ∀ k < n, p.coeff k = 0) (atOrder : p.coeff n ≠ 0) :
    p.natTrailingDegree = n := by
  refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero atOrder) ?_
  exact Polynomial.le_natTrailingDegree (fun hp => atOrder (by rw [hp, Polynomial.coeff_zero])) before

end Polynomial

/-- A polynomial multiplied by its coefficientwise conjugate. -/
def complexPolynomialNormSquare (p : Polynomial ℂ) : Polynomial ℂ :=
  p * p.map (starRingEnd ℂ)

/-- At a real point, the norm square polynomial of `p` takes the squared norm of `p` at that point. -/
theorem complexPolynomialNormSquare_eval_real (p : Polynomial ℂ) (t : ℝ) :
    (complexPolynomialNormSquare p).eval (t : ℂ) = (‖p.eval (t : ℂ)‖ ^ 2 : ℝ) := by
  rw [complexPolynomialNormSquare, Polynomial.eval_mul, Polynomial.eval_map]
  have real : starRingEnd ℂ (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  have hEval : p.eval₂ (starRingEnd ℂ) (t : ℂ) =
      starRingEnd ℂ (p.eval (t : ℂ)) := calc
    _ = p.eval₂ (starRingEnd ℂ) (starRingEnd ℂ (t : ℂ)) :=
      congrArg (p.eval₂ (starRingEnd ℂ)) real.symm
    _ = _ := Polynomial.eval₂_at_apply (starRingEnd ℂ) (t : ℂ)
  rw [hEval]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (p.eval (t : ℂ))

private theorem mapStar_order (p : Polynomial ℂ) (hp : p ≠ 0) :
    (p.map (starRingEnd ℂ)).natTrailingDegree = p.natTrailingDegree := by
  apply Polynomial.order_of_first_nonzero
  · intro k hk
    rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk, map_zero]
  · rw [Polynomial.coeff_map]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp)

private theorem mapStar_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) :
    p.map (starRingEnd ℂ) ≠ 0 := by
  intro h
  apply hp
  apply Polynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective
  rw [h, Polynomial.map_zero]

/-- The trailing degree of the norm square of a nonzero polynomial is twice the trailing degree of
    the polynomial. -/
theorem complexPolynomialNormSquare_order (p : Polynomial ℂ) (hp : p ≠ 0) :
    (complexPolynomialNormSquare p).natTrailingDegree = 2 * p.natTrailingDegree := by
  rw [complexPolynomialNormSquare, Polynomial.natTrailingDegree_mul hp
    (mapStar_ne_zero p hp),
    mapStar_order p hp, two_mul]

variable {d : ℕ}

/-- The weighted cube distance is symmetric. -/
theorem cubeWeightDistance_symm (weights : Fin d → ℕ) (x y : Cube d) :
    cubeWeightDistance weights y x = cubeWeightDistance weights x y := by
  unfold cubeWeightDistance
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = y i <;> simp [h, eq_comm]

end SymPlGH.TwoSorted
