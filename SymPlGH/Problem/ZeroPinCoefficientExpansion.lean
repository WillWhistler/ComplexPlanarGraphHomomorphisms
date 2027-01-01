module

public import SymPlGH.Problem.ZeroPinPartitionPolynomial

/-!
# Expand the pinned partition coefficients over the original ports
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH SymPlGH.Problem.CSP Polynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] (I : WeightedInstance K 2)

/-- The ports of the constraints: a constraint and a position in its arity. -/
abbrev ZeroPinPort := Σ c : I.Constraint, Fin (I.arity c)

/-- Binary gate words: a bit at each port of each constraint. -/
abbrev ZeroPinGateWords := ∀ c : I.Constraint, Fin (I.arity c) → Fin 2

/-- Original variable colours, gate port colours, and the monomial
choice at each individual leg. -/
abbrev ZeroPinCoefficientTerm :=
  (I.Variable → Fin 2) × ZeroPinGateWords I × (ZeroPinPort I → Bool)

/-- The coefficient of the chosen constant or linear term in one leg kernel. -/
def zeroPinLegCoefficient (x y : Fin 2) (linear : Bool) : K :=
  if linear = true ∧ x ≠ y then -(2 : K)⁻¹ else (2 : K)⁻¹

private theorem zeroPinKernelPolynomial_terms (x y : Fin 2) :
    zeroPinKernelPolynomial (K := K) x y =
      ∑ b : Bool, C (zeroPinLegCoefficient x y b) * X^b.toNat := by
  rw [Fintype.sum_bool]
  by_cases equal : x = y
  · simp [zeroPinKernelPolynomial, zeroPinLegCoefficient, equal, mul_add, add_comm]
  · simp [zeroPinKernelPolynomial, zeroPinLegCoefficient, equal, sub_eq_add_neg, mul_add, add_comm]

private theorem prod_monomial_factors {J : Type} [Fintype J] (weight : J → K) (power : J → ℕ) :
    (∏ j, C (weight j) * X^(power j)) = C (∏ j, weight j) * X^(∑ j, power j) := by
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]

abbrev ZeroPinCoefficientExpansion.leg (term : ZeroPinCoefficientTerm I) (port : ZeroPinPort I) : K :=
  zeroPinLegCoefficient (term.1 (I.variableAt port.1 port.2)) (term.2.1 port.1 port.2) (term.2.2 port)
open ZeroPinCoefficientExpansion

/-- Each summand has one fixed gate entry and one signed half per leg.
The requested monomial degree selects a summand with a zero or one. -/
def zeroPinCoefficientWeight (degree : ℕ) (term : ZeroPinCoefficientTerm I) : K :=
  (if ∑ port, (term.2.2 port).toNat = degree then 1 else 0) *
    (∏ c, I.signature c (term.2.1 c)) * ∏ port, leg I term port

/-- The monomial expansion keeps repeated occurrences at distinct ports. -/
theorem zeroPinnedPolynomial_coeff_sum (degree : ℕ) :
    (zeroPinnedPolynomial I).coeff degree = ∑ term : ZeroPinCoefficientTerm I, zeroPinCoefficientWeight I degree term := by
  have expanded : zeroPinnedPolynomial I = ∑ term : ZeroPinCoefficientTerm I,
      C (∏ c, I.signature c (term.2.1 c)) *
        (C (∏ port, leg I term port) * X^(∑ port, (term.2.2 port).toNat)) := by
    unfold zeroPinnedPolynomial
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Fintype.prod_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro words _
    let factors (p : ZeroPinPort I) := zeroPinKernelPolynomial (K := K) (σ (I.variableAt p.1 p.2)) (words p.1 p.2)
    rw [Finset.prod_mul_distrib, ← map_prod, ← Fintype.prod_sigma factors]
    dsimp only [factors]
    simp only [zeroPinKernelPolynomial_terms]
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro choices _
    exact congrArg (_ * ·) (prod_monomial_factors _ _)
  rw [expanded, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro term _
  rw [coeff_C_mul, coeff_C_mul, coeff_X_pow]
  unfold zeroPinCoefficientWeight
  by_cases selected : degree = ∑ port, (term.2.2 port).toNat
  · rw [ite_eq_left selected, ite_eq_left selected.symm, mul_one, one_mul]
  · rw [ite_eq_right selected, ite_eq_right (Ne.symm selected), mul_zero, mul_zero, zero_mul, zero_mul]

omit [Field K] in
/-- The number of coefficient terms is `2` to the number of variables plus twice the number of
    ports. -/
theorem zeroPinCoefficientTerm_card :
    Fintype.card (ZeroPinCoefficientTerm I) = 2^(Fintype.card I.Variable + 2 * Fintype.card (ZeroPinPort I)) := by
  simp only [ZeroPinCoefficientTerm, ZeroPinGateWords, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi,
    Fintype.card_fin, Fintype.card_bool]
  have ports : Fintype.card (ZeroPinPort I) = ∑ c, I.arity c := by
    simp only [ZeroPinPort, Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, ← ports, ← pow_add, ← pow_add, two_mul]

end SymPlGH.SheetSelector
