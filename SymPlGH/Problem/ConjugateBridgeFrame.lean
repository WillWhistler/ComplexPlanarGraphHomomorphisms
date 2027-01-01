module

public import SymPlGH.Problem.ConjugateBridgePolynomial
public import SymPlGH.Problem.CubeReturnNonnegativeSamples

/-!
# The interval identities of a conjugate Wheatstone bridge

The orders of the squared bridge polynomials recover the weighted
Hamming intervals. A recurring nonnegative cube chart therefore
imposes identities on the intervals of the original cube.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open PlanarHom.Structures (NonnegativeClass)
open scoped BigOperators Classical

variable {d : ℕ}

/-- The squared-modulus table, represented by polynomials in one real
sampling parameter. -/
def conjugateBridgeNormPolynomial (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) : Polynomial ℂ :=
  complexPolynomialNormSquare (conjugateBridgePolynomial weights ω p x y)

/-- The squared bridge with the boundary monomial removed. -/
def bridgeRelativeNormPolynomial (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) : Polynomial ℂ :=
  complexPolynomialNormSquare (bridgeRelativePolynomial weights ω p x y)

/-- At a real `t`, the conjugate bridge norm polynomial is the squared norm of the signed moment
    bridge kernel at the weights `ω j * t ^ weights j`. -/
theorem conjugateBridgeNormPolynomial_eval (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) (t : ℝ) :
    (conjugateBridgeNormPolynomial weights ω p x y).eval (t : ℂ) =
      (‖signedMomentBridgeKernel (cubeCoordinateProduct (fun j => ω j * (t : ℂ) ^ weights j))
          p (fun s => star (p s)) x y‖ ^ 2 : ℝ) := by
  rw [conjugateBridgeNormPolynomial, complexPolynomialNormSquare_eval_real,
    conjugateBridgePolynomial_eval]

private theorem normSquare_ne_zero {P : Polynomial ℂ} (h : P ≠ 0) :
    complexPolynomialNormSquare P ≠ 0 :=
  mul_ne_zero h fun zero => h
    (Polynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective
      (zero.trans (Polynomial.map_zero _).symm))

private theorem normSquare_mul (P Q : Polynomial ℂ) :
    complexPolynomialNormSquare (P * Q) =
      complexPolynomialNormSquare P * complexPolynomialNormSquare Q := by
  simp only [complexPolynomialNormSquare, Polynomial.map_mul]
  ring

/-- For positive weights, nonzero `ω` and unimodular `p`, the conjugate bridge norm polynomial at
    `x, y` is nonzero and has trailing degree four times the weighted distance from `x` to `y`. -/
theorem conjugateBridgeNormPolynomial_first (weights : Fin d → ℕ)
    (positive : ∀ j, 0 < weights j) (ω : Fin d → ℂ) (live : ∀ j, ω j ≠ 0)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x y : Cube d) :
    conjugateBridgeNormPolynomial weights ω p x y ≠ 0 ∧
      (conjugateBridgeNormPolynomial weights ω p x y).natTrailingDegree =
        4 * cubeWeightDistance weights x y := by
  obtain ⟨hne, order⟩ := conjugateBridgePolynomial_first weights positive ω live p unit x y
  refine ⟨normSquare_ne_zero hne, ?_⟩
  rw [conjugateBridgeNormPolynomial, complexPolynomialNormSquare_order _ hne, order]
  omega

/-- The relative bridge polynomial is symmetric in its two cube points. -/
theorem bridgeRelativePolynomial_symm (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) :
    bridgeRelativePolynomial weights ω p y x = bridgeRelativePolynomial weights ω p x y := by
  have sym (a b c e : Bool) :
      bridgeCoordinateExcess b a c e = bridgeCoordinateExcess a b c e := by
    cases a <;> cases b <;> rfl
  simp only [bridgeRelativePolynomial, bridgeExcessWeight, sym]

/-- The bridge relative norm polynomial is symmetric. -/
theorem bridgeRelativeNormPolynomial_symm (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) :
    bridgeRelativeNormPolynomial weights ω p y x =
      bridgeRelativeNormPolynomial weights ω p x y := by
  rw [bridgeRelativeNormPolynomial, bridgeRelativePolynomial_symm]
  rfl

private def boundaryPolynomial (weights : Fin d → ℕ) (ω : Fin d → ℂ) (x y : Cube d) :
    Polynomial ℂ :=
  Polynomial.monomial (2 * cubeWeightDistance weights x y)
    (cubeCoordinateProduct (fun j => ω j ^ 2) x y)

private theorem boundaryPolynomial_interval (weights : Fin d → ℕ)
    (positive : ∀ j, 0 < weights j) (ω : Fin d → ℂ) (x z y : Cube d)
    (within : InCubeInterval x z y) :
    boundaryPolynomial weights ω x z * boundaryPolynomial weights ω z y =
      boundaryPolynomial weights ω x y := by
  have distance := (cubeWeightDistance_eq_via_iff weights positive x z y).mpr within
  simp only [boundaryPolynomial, Polynomial.monomial_mul_monomial,
    cubeCoordinateProduct_between _ within]
  rw [← Nat.mul_add, ← distance]

private theorem boundaryPolynomial_ne_zero (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (live : ∀ j, ω j ≠ 0) (x y : Cube d) :
    boundaryPolynomial weights ω x y ≠ 0 := by
  intro zero
  have coeff := congrArg (fun P : Polynomial ℂ => P.coeff (2 * cubeWeightDistance weights x y)) zero
  simp only [boundaryPolynomial, Polynomial.coeff_monomial, Finsupp.single_apply, ite_true, Polynomial.coeff_zero] at coeff
  exact (Finset.prod_ne_zero_iff.mpr fun j (_ : j ∈ Finset.univ) => by
    by_cases eq : x j = y j <;> simp [eq, live]) coeff

/-- Infinitely many classified real samples give the exact
cross-multiplied product relation in the original cube. -/
theorem bridgeRelativeNormPolynomial_interval_of_samples
    (weights : Fin d → ℕ) (positive : ∀ j, 0 < weights j)
    (ω : Fin d → ℂ) (live : ∀ j, ω j ≠ 0)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (classified : Set.Infinite {t : ℝ | NonnegativeClass
      (fun x y => ((conjugateBridgeNormPolynomial weights ω p x y).eval (t : ℂ)).re)})
    (x z y : Cube d) (within : InCubeInterval x z y) :
    bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z := by
  let P := conjugateBridgeNormPolynomial weights ω p
  have first := conjugateBridgeNormPolynomial_first weights positive ω live p unit
  have realValue (t : ℝ) (u v : Cube d) : (P u v).eval (t : ℂ) = (((P u v).eval (t : ℂ)).re : ℂ) := by
    change (conjugateBridgeNormPolynomial weights ω p u v).eval (t : ℂ) = _
    rw [conjugateBridgeNormPolynomial_eval, Complex.ofReal_re]
  obtain ⟨k, frame, covers, recurring⟩ := recurrentCubeProductSample_of_nonnegativeClass P realValue
    (fun x => (first x x).1) (fun x y _ _ _ => (first x y).1) classified
  have hdiag (u : Cube d) : (P u u).natTrailingDegree = 0 := by
    change (conjugateBridgeNormPolynomial weights ω p u u).natTrailingDegree = 0
    simp [(first u u).2, cubeWeightDistance]
  have hoff (u v : Cube d) (ne : u ≠ v) : 0 < (P u v).natTrailingDegree := by
    change 0 < (conjugateBridgeNormPolynomial weights ω p u v).natTrailingDegree
    rw [(first u v).2]
    exact Nat.mul_pos (by decide) (cubeWeightDistance_pos_of_ne weights positive ne)
  have orders : (P x z).natTrailingDegree + (P z y).natTrailingDegree = (P x y).natTrailingDegree := by
    change (conjugateBridgeNormPolynomial weights ω p x z).natTrailingDegree +
      (conjugateBridgeNormPolynomial weights ω p z y).natTrailingDegree =
      (conjugateBridgeNormPolynomial weights ω p x y).natTrailingDegree
    rw [(first x z).2, (first z y).2, (first x y).2, ← Nat.mul_add,
      ← (cubeWeightDistance_eq_via_iff weights positive x z y).mpr within]
  have interval := polynomialFrame_intervalProduct recurring
    (polynomialFrame_between_of_orderAdd recurring covers hdiag hoff orders)
  let B := boundaryPolynomial weights ω
  let R := bridgeRelativeNormPolynomial weights ω p
  have split (u v : Cube d) : P u v = complexPolynomialNormSquare (B u v) * R u v :=
    normSquare_mul _ _
  change P x z * P z y = P x y * P z z at interval
  rw [split, split, split, split] at interval
  have products : complexPolynomialNormSquare (B x z) * complexPolynomialNormSquare (B z y) =
      complexPolynomialNormSquare (B x y) := by
    rw [← normSquare_mul]
    exact congrArg _ (boundaryPolynomial_interval weights positive ω x z y within)
  have diag : complexPolynomialNormSquare (B z z) = 1 := by
    have one : B z z = 1 := by
      change boundaryPolynomial weights ω z z = 1
      simp [boundaryPolynomial, cubeWeightDistance, cubeCoordinateProduct]
    simp [one, complexPolynomialNormSquare]
  have cancel := normSquare_ne_zero (boundaryPolynomial_ne_zero weights ω live x y)
  apply mul_left_cancel₀ cancel
  calc
    _ = (complexPolynomialNormSquare (B x z) * R x z) *
          (complexPolynomialNormSquare (B z y) * R z y) := by rw [← products]; ring
    _ = _ := by rw [interval, diag, one_mul, mul_assoc]

end SymPlGH.TwoSorted
