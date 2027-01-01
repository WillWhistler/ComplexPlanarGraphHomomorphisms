module

public import SymPlGH.Core.XZZInterpolationMatrix
public import SymPlGH.Core.XZZHomogeneousCoordinateChange

/-!
# Degree-three homogeneous interpolation with the coefficient change proved

Xia–Zhang–Zhao's interpolation matrix factors as a Vandermonde
matrix in the three spectral monomials and the matrix of an
invertible coordinate substitution on homogeneous polynomials.
-/

@[expose] public section

namespace SymPlGH.XZZ

open scoped BigOperators Matrix Kronecker

variable {K : Type*} [Field K]

theorem monomial_degree_sum (n : ℕ)
    (d : DegreeThreeMonomial n) :
    d.val 0 + d.val 1 + d.val 2 = n := by
  simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    using d.property

/-- Convert a degree-`n` exponent vector to the two free exponents
used by the Vandermonde node. -/
def monomialToDegreeThreeIndex (n : ℕ)
    (d : DegreeThreeMonomial n) : DegreeThreeIndex n := by
  have hsum := monomial_degree_sum n d
  refine ⟨(⟨d.val 0, by omega⟩, ⟨d.val 1, by omega⟩), ?_⟩
  dsimp
  omega

/-- The degree-three monomial indexing is injective. -/
theorem monomialToDegreeThreeIndex_injective (n : ℕ) :
    Function.Injective (monomialToDegreeThreeIndex n) := by
  intro d e h
  have hd := monomial_degree_sum n d
  have he := monomial_degree_sum n e
  have hzero : d.val 0 = e.val 0 := by
    have := congrArg (fun x : DegreeThreeIndex n => x.val.1.val) h
    simpa [monomialToDegreeThreeIndex] using this
  have hone : d.val 1 = e.val 1 := by
    have := congrArg (fun x : DegreeThreeIndex n => x.val.2.val) h
    simpa [monomialToDegreeThreeIndex] using this
  have htwo : d.val 2 = e.val 2 := by omega
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  fin_cases i <;> assumption

/-- Eigenvalue monomial associated to a homogeneous exponent vector. -/
def degreeThreeMonomialNode (n : ℕ) (alpha beta gamma : K)
    (d : DegreeThreeMonomial n) : K :=
  alpha ^ d.val 0 * beta ^ d.val 1 * gamma ^ d.val 2

/-- The monomial node is the indexed node. -/
theorem degreeThreeMonomialNode_eq_indexNode
    (n : ℕ) (alpha beta gamma : K)
    (d : DegreeThreeMonomial n) :
    degreeThreeMonomialNode n alpha beta gamma d =
      degreeThreeNode n alpha beta gamma
        (monomialToDegreeThreeIndex n d) := by
  have hsum := monomial_degree_sum n d
  have hthird : n - d.val 0 - d.val 1 = d.val 2 := by omega
  simp [degreeThreeMonomialNode, degreeThreeNode,
    monomialToDegreeThreeIndex, hthird]

/-- Without multiplicative relations the monomial nodes are distinct. -/
theorem degreeThreeMonomialNode_injective_of_no_relation
    (n : ℕ) (alpha beta gamma : K)
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 0)
    (hgamma : gamma ≠ 0)
    (hrelation : ∀ l m k : ℤ,
      l + m + k = 0 →
      alpha ^ l * beta ^ m * gamma ^ k = 1 →
      l = 0 ∧ m = 0 ∧ k = 0) :
    Function.Injective (degreeThreeMonomialNode n alpha beta gamma) := by
  intro d e h
  apply monomialToDegreeThreeIndex_injective n
  apply degreeThreeNode_injective_of_no_relation
    n alpha beta gamma halpha hbeta hgamma hrelation
  simpa only [← degreeThreeMonomialNode_eq_indexNode] using h

/-- Number the monomial nodes by `Fin` to use the standard
Vandermonde matrix. -/
noncomputable def numberedDegreeThreeMonomialNode
    (n : ℕ) (alpha beta gamma : K) :
    Fin (Fintype.card (DegreeThreeMonomial n)) → K :=
  fun i => degreeThreeMonomialNode n alpha beta gamma
    ((Fintype.equivFin (DegreeThreeMonomial n)).symm i)

/-- Without multiplicative relations, the degree-three interpolation nodes are distinct. -/
theorem numberedDegreeThreeMonomialNode_injective_of_no_relation
    (n : ℕ) (alpha beta gamma : K)
    (halpha : alpha ≠ 0) (hbeta : beta ≠ 0)
    (hgamma : gamma ≠ 0)
    (hrelation : ∀ l m k : ℤ,
      l + m + k = 0 →
      alpha ^ l * beta ^ m * gamma ^ k = 1 →
      l = 0 ∧ m = 0 ∧ k = 0) :
    Function.Injective (numberedDegreeThreeMonomialNode
      n alpha beta gamma) :=
  (degreeThreeMonomialNode_injective_of_no_relation
    n alpha beta gamma halpha hbeta hgamma hrelation).comp
      (Fintype.equivFin (DegreeThreeMonomial n)).symm.injective

end SymPlGH.XZZ
