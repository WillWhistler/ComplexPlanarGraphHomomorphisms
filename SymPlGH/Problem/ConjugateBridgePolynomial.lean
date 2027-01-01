module

public import SymPlGH.Problem.Directed.DirectedConjugateBridgeValue
public import SymPlGH.Problem.CubePolynomialFrame
public import SymPlGH.Problem.CubeIntervalCard
public import SymPlGH.Problem.Directed.DirectedCubeReturnPolynomial

/-!
# The leading monomial of the conjugate Wheatstone bridge

At a differing coordinate each private vertex uses one cross edge
to the boundary. Outside the boundary's difference set each private
colour that differs from the boundary contributes at least three
cross edges. The leading term consequently comes from equal private
colours in the Boolean interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {d : ℕ}

/-- Number of cross edges at a bit beyond the two required when the
boundary bits differ. -/
def bridgeCoordinateExcess (x y u v : Bool) : ℕ :=
  if x = y then
    if u = x then (if v = x then 0 else 3) else (if v = x then 3 else 4)
  else if u = v then 0 else 1

/-- The coordinate excess vanishes exactly when `u = v` and this common value is `x` or `y`. -/
theorem bridgeCoordinateExcess_eq_zero_iff (x y u v : Bool) :
    bridgeCoordinateExcess x y u v = 0 ↔ u = v ∧ (u = x ∨ u = y) := by
  cases x <;> cases y <;> cases u <;> cases v <;>
    simp [bridgeCoordinateExcess]

/-- The weighted exponent remaining after removing the leading
boundary monomial. -/
def bridgeExcessWeight (weights : Fin d → ℕ) (x y u v : Cube d) : ℕ :=
  ∑ j, weights j * bridgeCoordinateExcess (x j) (y j) (u j) (v j)

/-- The excess weight vanishes exactly when `u = v` lies in the cube interval between `x` and `y`. -/
theorem bridgeExcessWeight_eq_zero_iff (weights : Fin d → ℕ)
    (positive : ∀ i, 0 < weights i) (x y u v : Cube d) :
    bridgeExcessWeight weights x y u v = 0 ↔ u = v ∧ InCubeInterval x u y := by
  unfold bridgeExcessWeight
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    have all (j : Fin d) :=
      (bridgeCoordinateExcess_eq_zero_iff (x j) (y j) (u j) (v j)).mp
        ((Nat.mul_eq_zero.mp (h j (Finset.mem_univ j))).resolve_left (positive j).ne')
    exact ⟨funext fun j => (all j).1, fun j => (all j).2⟩
  · rintro ⟨rfl, within⟩ j _
    rw [(bridgeCoordinateExcess_eq_zero_iff _ _ _ _).mpr ⟨rfl, within j⟩, mul_zero]

/-- The bridge polynomial with its common boundary monomial removed. -/
def bridgeRelativePolynomial (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) : Polynomial ℂ :=
  ∑ u : Cube d, ∑ v : Cube d,
    Polynomial.C (p u * star (p v) *
      ∏ j, ω j ^ bridgeCoordinateExcess (x j) (y j) (u j) (v j)) *
      Polynomial.X ^ bridgeExcessWeight weights x y u v

/-- The full complex polynomial of the cell, with degree measured in
the common real sampling parameter. -/
def conjugateBridgePolynomial (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) : Polynomial ℂ :=
  Polynomial.monomial (2 * cubeWeightDistance weights x y)
    (cubeCoordinateProduct (fun j => ω j ^ 2) x y) *
    bridgeRelativePolynomial weights ω p x y

private theorem weightedMonomial_product (weights exponent : Fin d → ℕ) (ω : Fin d → ℂ) (t : ℂ) :
    (∏ j, (ω j * t ^ weights j) ^ exponent j) =
      (∏ j, ω j ^ exponent j) * t ^ (∑ j, weights j * exponent j) := by
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem bridgeBoundaryMonomial_eval (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (x y : Cube d) (t : ℂ) :
    (Polynomial.monomial (2 * cubeWeightDistance weights x y)
      (cubeCoordinateProduct (fun j => ω j ^ 2) x y)).eval t =
        cubeCoordinateProduct (fun j => (ω j * t ^ weights j)^2) x y := by
  let exponent (j : Fin d) : ℕ := if x j = y j then 0 else 2
  have prod (a : Fin d → ℂ) :
      cubeCoordinateProduct (fun j => a j ^ 2) x y = ∏ j, a j ^ exponent j := by
    unfold cubeCoordinateProduct
    apply Finset.prod_congr rfl
    intro j _
    by_cases eq : x j = y j <;> simp [exponent, eq]
  have hexp : 2 * cubeWeightDistance weights x y = ∑ j, weights j * exponent j := by
    unfold cubeWeightDistance
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : x j = y j <;> simp [exponent, eq, Nat.mul_comm]
  rw [Polynomial.eval_monomial, hexp, prod, prod, weightedMonomial_product]

/-- Evaluation is exactly the five-edge conjugate profile sum, with
no restriction on the complex sample. -/
theorem conjugateBridgePolynomial_eval (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) (t : ℂ) :
    (conjugateBridgePolynomial weights ω p x y).eval t =
      signedMomentBridgeKernel (cubeCoordinateProduct (fun j => ω j * t ^ weights j))
        p (fun s => star (p s)) x y := by
  unfold conjugateBridgePolynomial bridgeRelativePolynomial signedMomentBridgeKernel
  rw [Polynomial.eval_mul, bridgeBoundaryMonomial_eval]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  let a (j : Fin d) := ω j * t ^ weights j
  let b (j : Fin d) := bridgeCoordinateExcess (x j) (y j) (u j) (v j)
  have product : cubeCoordinateProduct (fun j => a j ^ 2) x y * (∏ j, a j ^ b j) =
      cubeCoordinateProduct a x u * cubeCoordinateProduct a y u *
        cubeCoordinateProduct a x v * cubeCoordinateProduct a y v * cubeCoordinateProduct a u v := by
    simp only [cubeCoordinateProduct, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    cases hx : x j <;> cases hy : y j <;> cases hu : u j <;> cases hv : v j <;>
      simp [b, bridgeCoordinateExcess, hx, hy, hu, hv, pow_succ, mul_assoc]
  have combine : (∏ j, ω j ^ b j) * t ^ bridgeExcessWeight weights x y u v =
      ∏ j, a j ^ b j := (weightedMonomial_product weights b ω t).symm
  change cubeCoordinateProduct (fun j => a j ^ 2) x y *
      ((p u * star (p v) * ∏ j, ω j ^ b j) * t ^ bridgeExcessWeight weights x y u v) = _
  rw [mul_assoc (p u * star (p v)), combine]
  rw [mul_left_comm, product]

/-- Every term at relative degree zero has equal private states in
the interval. Each such state contributes one. -/
theorem bridgeRelativePolynomial_constant (weights : Fin d → ℕ)
    (positive : ∀ i, 0 < weights i) (ω : Fin d → ℂ) (p : Cube d → ℂ)
    (unit : ∀ x, p x * star (p x) = 1) (x y : Cube d) :
    (bridgeRelativePolynomial weights ω p x y).coeff 0 = ((cubeInterval x y).card : ℂ) := by
  unfold bridgeRelativePolynomial
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have read (u v : Cube d) :
      (if 0 = bridgeExcessWeight weights x y u v then
        p u * star (p v) * ∏ j, ω j ^ bridgeCoordinateExcess (x j) (y j) (u j) (v j)
        else 0) = if u = v ∧ u ∈ cubeInterval x y then 1 else 0 := by
    have iff : 0 = bridgeExcessWeight weights x y u v ↔ u = v ∧ u ∈ cubeInterval x y := by
      rw [eq_comm (a := (0 : ℕ)), bridgeExcessWeight_eq_zero_iff weights positive, mem_cubeInterval]
    by_cases hz : 0 = bridgeExcessWeight weights x y u v
    · rw [ite_eq_left hz, ite_eq_left (iff.mp hz)]
      obtain ⟨rfl, within⟩ := iff.mp hz
      have all (j : Fin d) : bridgeCoordinateExcess (x j) (y j) (u j) (u j) = 0 :=
        (bridgeCoordinateExcess_eq_zero_iff _ _ _ _).mpr ⟨rfl, (mem_cubeInterval.mp within) j⟩
      simp only [unit, all, pow_zero, Finset.prod_const_one, mul_one]
    · rw [ite_eq_right hz, ite_eq_right (iff.not.mp hz)]
  simp_rw [read]
  have reduce (u : Cube d) :
      (∑ v : Cube d, if u = v ∧ u ∈ cubeInterval x y then (1 : ℂ) else 0) =
        if u ∈ cubeInterval x y then 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ ne
      simp [Ne.symm ne]
    · simp
  simp_rw [reduce]
  rw [← Finset.sum_filter]
  rw [show Finset.univ.filter (· ∈ cubeInterval x y) = cubeInterval x y by ext u; simp]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The bridge polynomial never vanishes identically. Its first
degree is twice the weighted boundary distance. -/
theorem conjugateBridgePolynomial_first (weights : Fin d → ℕ)
    (positive : ∀ j, 0 < weights j) (ω : Fin d → ℂ) (live : ∀ j, ω j ≠ 0)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x y : Cube d) :
    conjugateBridgePolynomial weights ω p x y ≠ 0 ∧
      (conjugateBridgePolynomial weights ω p x y).natTrailingDegree =
        2 * cubeWeightDistance weights x y := by
  have constantLive : (bridgeRelativePolynomial weights ω p x y).coeff 0 ≠ 0 := by
    rw [bridgeRelativePolynomial_constant weights positive ω p unit, cubeInterval_card]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have coeffLive : cubeCoordinateProduct (fun j => ω j ^ 2) x y ≠ 0 := by
    unfold cubeCoordinateProduct
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by split <;> simp [live]
  have relLive : bridgeRelativePolynomial weights ω p x y ≠ 0 := by
    intro h
    exact constantLive (by rw [h, Polynomial.coeff_zero])
  have monoLive : Polynomial.monomial (2 * cubeWeightDistance weights x y)
      (cubeCoordinateProduct (fun j => ω j ^ 2) x y) ≠ 0 := by
    intro h
    exact coeffLive (by
      have eq := congrArg (fun q : Polynomial ℂ => q.coeff (2 * cubeWeightDistance weights x y)) h
      simpa using eq)
  unfold conjugateBridgePolynomial
  refine ⟨mul_ne_zero monoLive relLive, ?_⟩
  rw [Polynomial.natTrailingDegree_mul monoLive relLive, Polynomial.natTrailingDegree_monomial coeffLive,
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr constantLive), add_zero]

end SymPlGH.TwoSorted
