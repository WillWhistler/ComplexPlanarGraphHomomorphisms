module

public import SymPlGH.Core.AffinePolynomialSpecializationFiniteSpan

/-!
# Finite-dimensional polynomial functions on a matrix subgroup

Evaluating a polynomial on a matrix subgroup gives a function on
that group. The orbit under right translation spans a finite-
dimensional space because the polynomial orbit already does. Working
with actual functions avoids imposing polynomial equality outside the
subgroup. This is the coordinate-space route toward a representation
whose kernel is a specified closed normal subgroup.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K] [Infinite K]
  [Fintype X] [DecidableEq X]

/-- Evaluate a matrix-coordinate polynomial on a subgroup of
invertible matrices. -/
noncomputable def matrixPolynomialFunctionEval
    (G : Subgroup (Matrix X X K)ˣ) :
    MvPolynomial (X × X) K →ₗ[K] (G → K) where
  toFun := fun polynomial g =>
    MvPolynomial.eval (matrixCoordinates (g.1 : Matrix X X K))
      polynomial
  map_add' := by
    intro p q
    funext g
    simp
  map_smul' := by
    intro scalar p
    funext g
    simp [MvPolynomial.smul_eq_C_mul]

/-- The function obtained by translating a polynomial by a group
element on the right. -/
noncomputable def matrixPolynomialOrbitFunction
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K)
    (right : G) : G → K :=
  fun left =>
    MvPolynomial.eval
      (matrixCoordinates ((left * right : G).1 : Matrix X X K))
      polynomial

omit [Infinite K] in
/-- The orbit function is the evaluation of the translated polynomial. -/
theorem matrixPolynomialOrbitFunction_eq_eval_translate
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K)
    (right : G) :
    matrixPolynomialOrbitFunction G polynomial right =
      matrixPolynomialFunctionEval G
        (matrixPolynomialRightTranslate polynomial
          (right.1 : Matrix X X K)) := by
  funext left
  exact (eval_matrixPolynomialRightTranslate polynomial
    (left.1 : Matrix X X K) (right.1 : Matrix X X K)).symm

/-- The right-translation orbit span of a polynomial, as functions
on one matrix subgroup. -/
noncomputable def matrixPolynomialFunctionOrbitSpace
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K) :
    Submodule K (G → K) :=
  Submodule.span K
    (Set.range (matrixPolynomialOrbitFunction G polynomial))

omit [Infinite K] in
/-- The orbit space of a polynomial function is finite-dimensional. -/
theorem matrixPolynomialFunctionOrbitSpace_finiteDimensional
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K) :
    FiniteDimensional K
      (matrixPolynomialFunctionOrbitSpace G polynomial) := by
  let source := matrixPolynomialRightOrbitSpace polynomial
  let target := source.map (matrixPolynomialFunctionEval G)
  letI : FiniteDimensional K source :=
    matrixPolynomialRightOrbitSpace_finiteDimensional polynomial
  have htarget : FiniteDimensional K target := inferInstance
  letI : FiniteDimensional K target := htarget
  apply Submodule.finiteDimensional_of_le (S₂ := target)
  apply Submodule.span_le.mpr
  rintro function ⟨right, rfl⟩
  rw [matrixPolynomialOrbitFunction_eq_eval_translate]
  apply Submodule.mem_map_of_mem
  exact Submodule.subset_span
    ⟨(right.1 : Matrix X X K), rfl⟩

/-- Precomposition by right multiplication on the group, as a
linear map on the full function space. -/
def matrixFunctionRightTranslate
    (G : Subgroup (Matrix X X K)ˣ) (right : G) :
    (G → K) →ₗ[K] (G → K) where
  toFun := fun function left => function (left * right)
  map_add' := by intro f g; funext left; rfl
  map_smul' := by intro scalar f; funext left; rfl

end SymPlGH
