module

public import SymPlGH.Problem.Directed.DirectedCubePathPolynomial
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial identities in a cube frame

A product chart holding on infinitely many scalar samples gives
polynomial identities along the Boolean intervals of the chart.
With nonzero entries and diagonal order zero, the trailing orders
satisfy the triangle inequality. When positive off-diagonal orders
are available, equality in this inequality characterizes the intervals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

/-- Entry of a tensor with diagonal one and one cross weight per
Boolean coordinate. -/
def cubeCoordinateProduct {K : Type} [CommMonoid K] {d : ℕ}
    (parameter : Fin d → K) (x y : Cube d) : K :=
  ∏ j, if x j = y j then 1 else parameter j

/-- For `z` in the cube interval between `x` and `y`, the coordinate product from `x` to `z` times
    that from `z` to `y` is the coordinate product from `x` to `y`. -/
theorem cubeCoordinateProduct_between {K : Type} [CommMonoid K] {d : ℕ}
    (parameter : Fin d → K) {x z y : Cube d}
    (within : InCubeInterval x z y) :
    cubeCoordinateProduct parameter x z * cubeCoordinateProduct parameter z y =
      cubeCoordinateProduct parameter x y := by
  unfold cubeCoordinateProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases within j with here | there
  · simp [here]
  · simp [there]

/-- The product form of the evaluated tables in a single fixed
Boolean frame. The scalar and the factor values can vary with the
sample. -/
def CubeProductSample {K : Type} [Field K] {V : Type} {d : ℕ}
    (P : V → V → Polynomial K) (frame : V → Cube d) (t : K) : Prop :=
  ∃ (amplitude : V → K) (parameter : Fin d → K),
    (∀ x y, (P x y).eval t ≠ 0) ∧
      ∀ x y, (P x y).eval t =
        amplitude x * amplitude y * cubeCoordinateProduct parameter (frame x) (frame y)

variable {K V : Type} [Field K] {d : ℕ}
variable {P : V → V → Polynomial K} {frame : V → Cube d}

/-- A cube product sample has every entry of `P` nonzero. -/
theorem CubeProductSample.entries_ne_zero {t : K} (h : CubeProductSample P frame t) :
    ∀ x y, P x y ≠ 0 := by
  obtain ⟨_, _, nonzero, _⟩ := h
  intro x y hzero
  exact nonzero x y (by simp [hzero])

/-- For `z` in the cube interval between `x` and `y`, the frame entries satisfy `P x z * P z y = P
    x y * P z z`. -/
theorem polynomialFrame_intervalProduct
    (samples : Set.Infinite {t | CubeProductSample P frame t})
    {x z y : V} (within : InCubeInterval (frame x) (frame z) (frame y)) :
    P x z * P z y = P x y * P z z := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine samples.mono ?_
  intro t h
  obtain ⟨a, ρ, _, shape⟩ := h
  have collapse := cubeCoordinateProduct_between ρ within
  change ((P x z) * (P z y)).eval t = ((P x y) * (P z z)).eval t
  simp only [Polynomial.eval_mul, shape]
  rw [show cubeCoordinateProduct ρ (frame z) (frame z) = 1 by simp [cubeCoordinateProduct]]
  linear_combination (a x * a z * a z * a y) * collapse

/-- The coordinatewise median lies in all three intervals. -/
def cubeMedian {d : ℕ} (x z y : Cube d) : Cube d :=
  fun j => if x j = y j then x j else z j

private theorem cubeMedian_intervals {d : ℕ} (x z y : Cube d) :
    InCubeInterval x (cubeMedian x z y) y ∧
    InCubeInterval x (cubeMedian x z y) z ∧
    InCubeInterval z (cubeMedian x z y) y := by
  unfold InCubeInterval cubeMedian
  refine ⟨?_, ?_, ?_⟩ <;> intro j <;>
    cases x j <;> cases z j <;> cases y j <;> simp

/-- Trailing degrees add along a cube interval in a polynomial frame. -/
theorem polynomialFrame_intervalOrder
    (samples : Set.Infinite {t | CubeProductSample P frame t})
    (diagonal : ∀ x, (P x x).natTrailingDegree = 0)
    {x z y : V} (within : InCubeInterval (frame x) (frame z) (frame y)) :
    (P x z).natTrailingDegree + (P z y).natTrailingDegree = (P x y).natTrailingDegree := by
  obtain ⟨t, ht⟩ := samples.nonempty
  have nonzero := CubeProductSample.entries_ne_zero ht
  have h := congrArg Polynomial.natTrailingDegree (polynomialFrame_intervalProduct samples within)
  rw [Polynomial.natTrailingDegree_mul (nonzero x z) (nonzero z y),
    Polynomial.natTrailingDegree_mul (nonzero x y) (nonzero z z), diagonal z, add_zero] at h
  exact h

/-- In a surjective polynomial frame with infinitely many cube product samples, trailing order `0`
    on the diagonal and positive order off it, if the orders of `P x z` and `P z y` add up to that
    of `P x y`, then `frame z` lies in the cube interval between `frame x` and `frame y`. -/
theorem polynomialFrame_between_of_orderAdd
    (samples : Set.Infinite {t | CubeProductSample P frame t})
    (surjective : Function.Surjective frame)
    (diagonal : ∀ x, (P x x).natTrailingDegree = 0)
    (offDiagonal : ∀ x y, x ≠ y → 0 < (P x y).natTrailingDegree)
    {x z y : V}
    (orders : (P x z).natTrailingDegree + (P z y).natTrailingDegree = (P x y).natTrailingDegree) :
    InCubeInterval (frame x) (frame z) (frame y) := by
  obtain ⟨w, hw⟩ := surjective (cubeMedian (frame x) (frame z) (frame y))
  obtain ⟨xy, xz, zy⟩ := cubeMedian_intervals (frame x) (frame z) (frame y)
  rw [← hw] at xy xz zy
  rw [← polynomialFrame_intervalOrder samples diagonal xy,
      ← polynomialFrame_intervalOrder samples diagonal xz,
      ← polynomialFrame_intervalOrder samples diagonal zy] at orders
  have eq : w = z := by
    by_contra ne
    have positive := offDiagonal w z ne
    omega
  rwa [eq] at xy

end SymPlGH.TwoSorted
