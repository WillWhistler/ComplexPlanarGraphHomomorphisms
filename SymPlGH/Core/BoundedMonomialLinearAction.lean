module

public import SymPlGH.Core.BoundedMonomialCoefficientExpansion
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear action on bounded monomial features

A linear polynomial substitution in the coordinates induces an exact
linear operator on all total-degree at most `n` monomial features.
Its matrix entries are the explicit coefficients of the substituted
monomials. A fixed-presentation coefficient compiler and bit-cost
bound are separate obligations.
-/

@[expose] public section

namespace SymPlGH

variable (C F : Type) [Fintype C] [DecidableEq C] [Field F]

/-- Substitute a family of degree-at-most-one coordinate polynomials
into one bounded monomial. -/
noncomputable def substitutedBoundedMonomial (n : ℕ)
    (entry : C → MvPolynomial C F)
    (e : BoundedMonomialExponent C n) : MvPolynomial C F :=
  ∏ c : C, (entry c) ^ (e.1 c).val

/-- Substituting linear forms into a bounded monomial keeps the total degree at most `n`. -/
theorem substitutedBoundedMonomial_totalDegree_le (n : ℕ)
    (entry : C → MvPolynomial C F)
    (hentry : ∀ c, (entry c).totalDegree ≤ 1)
    (e : BoundedMonomialExponent C n) :
    (substitutedBoundedMonomial C F n entry e).totalDegree ≤ n := by
  classical
  unfold substitutedBoundedMonomial
  calc
    (∏ c : C, (entry c) ^ (e.1 c).val).totalDegree ≤
        ∑ c : C, ((entry c) ^ (e.1 c).val).totalDegree := by
      simpa using MvPolynomial.totalDegree_finsetProd
        (Finset.univ : Finset C)
        (fun c => (entry c) ^ (e.1 c).val)
    _ ≤ ∑ c : C, (e.1 c).val := by
      apply Finset.sum_le_sum
      intro c _
      calc
        ((entry c) ^ (e.1 c).val).totalDegree ≤
            (e.1 c).val * (entry c).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
        _ ≤ (e.1 c).val := by
          simpa using Nat.mul_le_mul_left (e.1 c).val (hentry c)
    _ ≤ n := e.2

/-- The coefficient row for a linear substitution is the explicit
monomial-coefficient lookup of the substituted polynomial. -/
noncomputable def boundedMonomialSubstitutionCoefficients (n : ℕ)
    (entry : C → MvPolynomial C F)
    (_hentry : ∀ c, (entry c).totalDegree ≤ 1)
    (e : BoundedMonomialExponent C n) :
    BoundedMonomialExponent C n → F :=
  fun f => (substitutedBoundedMonomial C F n entry e).coeff
    (boundedExponentFinsupp C n f)

/-- The substituted monomial is the combination of bounded monomials with the substitution
    coefficients. -/
theorem boundedMonomialSubstitutionCoefficients_spec (n : ℕ)
    (entry : C → MvPolynomial C F)
    (hentry : ∀ c, (entry c).totalDegree ≤ 1)
    (e : BoundedMonomialExponent C n) :
    ∑ f : BoundedMonomialExponent C n,
        boundedMonomialSubstitutionCoefficients C F n entry hentry e f •
          boundedMonomial C F n f =
      substitutedBoundedMonomial C F n entry e :=
  boundedMonomial_coefficient_expansion C F n
    (substitutedBoundedMonomial C F n entry e)
    (substitutedBoundedMonomial_totalDegree_le C F n entry hentry e)

/-- Exact linear action on the fixed-dimensional bounded feature
space. Its coefficient formula is exact; compiling that formula
over a supplied field presentation remains a separate bit-cost task. -/
noncomputable def boundedMonomialSubstitutionAction (n : ℕ)
    (entry : C → MvPolynomial C F)
    (hentry : ∀ c, (entry c).totalDegree ≤ 1) :
    (BoundedMonomialExponent C n → F) →ₗ[F]
      (BoundedMonomialExponent C n → F) where
  toFun v e :=
    ∑ f : BoundedMonomialExponent C n,
      boundedMonomialSubstitutionCoefficients C F n entry hentry e f * v f
  map_add' v w := by
    funext e
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    ring

/-- Evaluating the linear action is exactly evaluating the bounded
features after substituting the coordinate polynomials. -/
theorem boundedMonomialSubstitutionAction_apply_feature (n : ℕ)
    (entry : C → MvPolynomial C F)
    (hentry : ∀ c, (entry c).totalDegree ≤ 1)
    (coordinates : C → F) :
    boundedMonomialSubstitutionAction C F n entry hentry
        (boundedMonomialFeatureVector C F n coordinates) =
      boundedMonomialFeatureVector C F n
        (fun c => MvPolynomial.eval coordinates (entry c)) := by
  classical
  funext e
  have hpoly := boundedMonomialSubstitutionCoefficients_spec
    C F n entry hentry e
  have heval := congrArg (MvPolynomial.eval coordinates) hpoly
  simpa [boundedMonomialSubstitutionAction,
    boundedMonomialFeatureVector, polynomialFeatureVector,
    substitutedBoundedMonomial,
    MvPolynomial.eval_sum,
    MvPolynomial.eval_prod, Finset.sum_mul,
    boundedMonomial] using heval

end SymPlGH
