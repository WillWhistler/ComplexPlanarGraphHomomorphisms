module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivAssignmentCandidates
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedCoefficientOutputSize
public import Mathlib
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedEncodedValue
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivWeightFiberMoments
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedUniformThickenedSemantics
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedPolynomialFiniteQuery
public import SymPlGH.Complexity.Structured.VariableIntegerPolynomialEval
public import SymPlGH.Core.Finite.FinitePowerSums
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Multiplicative primary part of an integer polynomial

For a fixed prime element of ℤ[X], the primary part of a nonzero
polynomial is the corresponding power at its finite multiplicity;
the primary part of zero is zero. Prime filtering uses this
multiplicative map, while a costed candidate-row printer supplies
its finite input-dependent values.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- The p-primary part of one integer polynomial. The zero branch
matches the matrix zero-entry convention in BG's prime filter. -/
noncomputable def polynomialPrimePart
    (p value : Polynomial ℤ) : Polynomial ℤ :=
  if value = 0 then 0 else p ^ multiplicity p value

/-- The prime part of zero is zero. -/
@[simp] theorem polynomialPrimePart_zero
    (p : Polynomial ℤ) :
    polynomialPrimePart p 0 = 0 := by
  simp [polynomialPrimePart]

/-- The prime part of one is one. -/
theorem polynomialPrimePart_one
    (p : Polynomial ℤ) (hp : Prime p) :
    polynomialPrimePart p 1 = 1 := by
  simp [polynomialPrimePart,
    multiplicity_one_right]

/-- The prime part is multiplicative. -/
theorem polynomialPrimePart_mul
    (p : Polynomial ℤ) (hp : Prime p)
    (first second : Polynomial ℤ) :
    polynomialPrimePart p (first * second) =
      polynomialPrimePart p first *
        polynomialPrimePart p second := by
  by_cases hfirst : first = 0
  · simp [polynomialPrimePart, hfirst]
  by_cases hsecond : second = 0
  · simp [polynomialPrimePart, hsecond]
  have hproduct : first * second ≠ 0 :=
    mul_ne_zero hfirst hsecond
  have hfinite : FiniteMultiplicity p (first * second) :=
    FiniteMultiplicity.of_prime_left hp hproduct
  simp [polynomialPrimePart, hfirst, hsecond, hproduct,
    multiplicity_mul hp hfinite, pow_add]

/-- The primary-part operation is a multiplicative map, including
the zero input. -/
noncomputable def polynomialPrimePartHom
    (p : Polynomial ℤ) (hp : Prime p) :
    Polynomial ℤ →* Polynomial ℤ where
  toFun := polynomialPrimePart p
  map_one' := polynomialPrimePart_one p hp
  map_mul' := polynomialPrimePart_mul p hp

/-- The prime part homomorphism sends zero to zero. -/
@[simp] theorem polynomialPrimePartHom_zero
    (p : Polynomial ℤ) (hp : Prime p) :
    polynomialPrimePartHom p hp 0 = 0 := by
  exact polynomialPrimePart_zero p

end SymPlGH.Problem.GraphMatrix
