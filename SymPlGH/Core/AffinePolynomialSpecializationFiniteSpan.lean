module

public import SymPlGH.Core.AffinePolynomialProductClosure
public import SymPlGH.Core.Matrix.MatrixPolynomialMonoidClosure

/-!
# Finite spans of one-sided polynomial specializations

A polynomial on a product of affine spaces has only finitely many
monomials in either coordinate block. Holding the right input fixed
therefore places every resulting left-side polynomial in one fixed
finite-dimensional vector space. This is the local-finiteness input
for the regular-representation construction, before any algebraic
group quotient is introduced.
-/

@[expose] public section

namespace SymPlGH

variable {ι κ K : Type*} [Field K]

/-- Specialize the right variables of a polynomial on a sum of two
coordinate spaces, retaining a polynomial in the left variables. -/
noncomputable def specializeAffineRight
    (polynomial : MvPolynomial (ι ⊕ κ) K)
    (right : κ → K) : MvPolynomial ι K :=
  (MvPolynomial.map (MvPolynomial.eval right))
    ((MvPolynomial.sumRingEquiv K ι κ) polynomial)

/-- Evaluating a right specialisation is evaluating at the merged point. -/
theorem eval_specializeAffineRight
    (polynomial : MvPolynomial (ι ⊕ κ) K)
    (left : ι → K) (right : κ → K) :
    MvPolynomial.eval left (specializeAffineRight polynomial right) =
      MvPolynomial.eval (affineMerge left right) polynomial := by
  let lhs : MvPolynomial (ι ⊕ κ) K →+* K :=
    (MvPolynomial.eval left).comp
      ((MvPolynomial.map (MvPolynomial.eval right)).comp
        (MvPolynomial.sumRingEquiv K ι κ).toRingHom)
  have heq : lhs = MvPolynomial.eval (affineMerge left right) := by
    apply MvPolynomial.ringHom_ext
    · intro scalar
      simp [lhs, affineMerge]
    · intro index
      cases index <;> simp [lhs, affineMerge]
  exact congrArg (fun hom : MvPolynomial (ι ⊕ κ) K →+* K =>
    hom polynomial) heq

/-- The set of all right specializations lies in a finite-dimensional
span whose generators come from the left-variable support of the
original polynomial. -/
theorem specializeAffineRight_finite_span
    (polynomial : MvPolynomial (ι ⊕ κ) K) :
    ∃ space : Submodule K (MvPolynomial ι K),
      FiniteDimensional K space ∧
      ∀ right : κ → K,
        specializeAffineRight polynomial right ∈ space := by
  classical
  let expanded : MvPolynomial ι (MvPolynomial κ K) :=
    (MvPolynomial.sumRingEquiv K ι κ) polynomial
  let space : Submodule K (MvPolynomial ι K) :=
    Submodule.span K
      ((fun exponents : ι →₀ ℕ =>
          MvPolynomial.monomial exponents (1 : K)) ''
        (expanded.support : Set (ι →₀ ℕ)))
  refine ⟨space, ?_, ?_⟩
  · exact FiniteDimensional.span_of_finite K
      (expanded.support.finite_toSet.image _)
  · intro right
    let specialized : MvPolynomial ι K :=
      (MvPolynomial.map (MvPolynomial.eval right)) expanded
    change specialized ∈ space
    rw [MvPolynomial.as_sum specialized]
    apply Submodule.sum_mem
    intro exponents hsupport
    have hExpanded : exponents ∈ expanded.support :=
      MvPolynomial.support_map_subset _ expanded hsupport
    have hmonomial :
        MvPolynomial.monomial exponents (1 : K) ∈ space := by
      apply Submodule.subset_span
      exact ⟨exponents, hExpanded, rfl⟩
    convert space.smul_mem
      (specialized.coeff exponents) hmonomial using 1
    simp [MvPolynomial.smul_monomial]

section MatrixTranslation

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Pull a polynomial back along matrix multiplication, using two
independent blocks of matrix coordinates. -/
noncomputable def matrixProductPolynomial
    (polynomial : MvPolynomial (X × X) K) :
    MvPolynomial ((X × X) ⊕ (X × X)) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun ij => ∑ middle : X,
      MvPolynomial.X (Sum.inl (ij.1, middle)) *
        MvPolynomial.X (Sum.inr (middle, ij.2))) polynomial

omit [DecidableEq X] in
/-- Evaluating the product polynomial at a merged point evaluates the polynomial at the product
    matrix. -/
theorem eval_matrixProductPolynomial
    (polynomial : MvPolynomial (X × X) K)
    (left right : X × X → K) :
    MvPolynomial.eval (affineMerge left right)
        (matrixProductPolynomial polynomial) =
      MvPolynomial.eval (matrixCoordinateProduct left right)
        polynomial := by
  let coordinate : X × X →
      MvPolynomial ((X × X) ⊕ (X × X)) K :=
    fun ij => ∑ middle : X,
      MvPolynomial.X (Sum.inl (ij.1, middle)) *
        MvPolynomial.X (Sum.inr (middle, ij.2))
  have hcoordinate :
      (fun ij => MvPolynomial.eval (affineMerge left right)
        (coordinate ij)) = matrixCoordinateProduct left right := by
    funext ij
    simp [coordinate, affineMerge, matrixCoordinateProduct]
  change MvPolynomial.eval (affineMerge left right)
      (MvPolynomial.eval₂ MvPolynomial.C coordinate polynomial) = _
  rw [← hcoordinate]
  exact (MvPolynomial.eval_assoc coordinate
    (affineMerge left right) polynomial).symm

/-- A right translate of a matrix-coordinate polynomial, expressed
again as a polynomial in the left matrix entries. -/
noncomputable def matrixPolynomialRightTranslate
    (polynomial : MvPolynomial (X × X) K)
    (right : Matrix X X K) : MvPolynomial (X × X) K :=
  specializeAffineRight (matrixProductPolynomial polynomial)
    (matrixCoordinates right)

omit [DecidableEq X] in
/-- Evaluating the right translate of a matrix polynomial by `right` at `left` is evaluating the
    polynomial at `left * right`. -/
theorem eval_matrixPolynomialRightTranslate
    (polynomial : MvPolynomial (X × X) K)
    (left right : Matrix X X K) :
    MvPolynomial.eval (matrixCoordinates left)
        (matrixPolynomialRightTranslate polynomial right) =
      MvPolynomial.eval (matrixCoordinates (left * right))
        polynomial := by
  rw [matrixPolynomialRightTranslate, eval_specializeAffineRight,
    eval_matrixProductPolynomial, ← matrixCoordinates_mul]

omit [DecidableEq X] in
/-- All right translates of one polynomial lie in a common finite-
dimensional space of matrix-coordinate polynomials. -/
theorem matrixPolynomialRightTranslate_finite_span
    (polynomial : MvPolynomial (X × X) K) :
    ∃ space : Submodule K (MvPolynomial (X × X) K),
      FiniteDimensional K space ∧
      ∀ right : Matrix X X K,
        matrixPolynomialRightTranslate polynomial right ∈ space := by
  obtain ⟨space, hfinite, hspecialize⟩ :=
    specializeAffineRight_finite_span
      (matrixProductPolynomial polynomial)
  exact ⟨space, hfinite, fun right =>
    hspecialize (matrixCoordinates right)⟩

/-- The vector space generated by every right translate of one
matrix-coordinate polynomial. -/
noncomputable def matrixPolynomialRightOrbitSpace
    (polynomial : MvPolynomial (X × X) K) :
    Submodule K (MvPolynomial (X × X) K) :=
  Submodule.span K
    (Set.range (matrixPolynomialRightTranslate polynomial))

omit [DecidableEq X] in
/-- The span of the right translates of a matrix polynomial is finite-dimensional. -/
theorem matrixPolynomialRightOrbitSpace_finiteDimensional
    (polynomial : MvPolynomial (X × X) K) :
    FiniteDimensional K (matrixPolynomialRightOrbitSpace polynomial) := by
  obtain ⟨space, hfinite, htranslate⟩ :=
    matrixPolynomialRightTranslate_finite_span polynomial
  letI : FiniteDimensional K space := hfinite
  apply Submodule.finiteDimensional_of_le (S₂ := space)
  apply Submodule.span_le.mpr
  rintro translate ⟨right, rfl⟩
  exact htranslate right

section InfiniteField

variable [Infinite K]

end InfiniteField

end MatrixTranslation

end SymPlGH
