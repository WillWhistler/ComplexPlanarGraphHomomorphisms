module

public import SymPlGH.Core.Matrix.MatrixPolynomialFunctionOrbit

/-!
# Right orbits of determinant-localized matrix functions

Regular functions on `GL_n` may need powers of the determinant in
their denominators. A right orbit of `p / det^m` still spans a
finite-dimensional space: its elements are polynomial-orbit functions
divided by the same fixed power of the determinant.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K] [Infinite K]
  [Fintype X] [DecidableEq X]

/-- Divide each value of a function on a matrix subgroup by the
chosen determinant power. -/
noncomputable def matrixDetLocalization
    (G : Subgroup (Matrix X X K)ˣ) (power : ℕ) :
    (G → K) →ₗ[K] (G → K) where
  toFun := fun function g =>
    function g / ((g.1 : Matrix X X K).det ^ power)
  map_add' := by
    intro first second
    funext g
    simp [add_div]
  map_smul' := by
    intro scalar function
    funext g
    simp [smul_eq_mul, mul_div_assoc]

/-- Right translate of a determinant-localized polynomial function. -/
noncomputable def matrixDetLocalizedOrbitFunction
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K)
    (power : ℕ) (right : G) : G → K :=
  fun left =>
    MvPolynomial.eval
        (matrixCoordinates ((left * right : G).1 : Matrix X X K))
        polynomial /
      (((left * right : G).1 : Matrix X X K).det ^ power)

omit [Infinite K] in
/-- The localised orbit function is the translated polynomial divided by a power of the
    determinant. -/
theorem matrixDetLocalizedOrbitFunction_eq
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K)
    (power : ℕ) (right : G) :
    matrixDetLocalizedOrbitFunction G polynomial power right =
      ((right.1 : Matrix X X K).det ^ power)⁻¹ •
        matrixDetLocalization G power
          (matrixPolynomialOrbitFunction G polynomial right) := by
  funext left
  change MvPolynomial.eval
      (matrixCoordinates ((left * right : G).1 : Matrix X X K))
        polynomial /
        (((left * right : G).1 : Matrix X X K).det ^ power) =
    ((right.1 : Matrix X X K).det ^ power)⁻¹ *
      (MvPolynomial.eval
        (matrixCoordinates ((left * right : G).1 : Matrix X X K))
          polynomial /
        ((left.1 : Matrix X X K).det ^ power))
  rw [show ((left * right : G).1 : Matrix X X K) =
      (left.1 : Matrix X X K) * (right.1 : Matrix X X K) by rfl,
    Matrix.det_mul, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The function space spanned by the right orbit of `p / det^m`. -/
noncomputable def matrixDetLocalizedOrbitSpace
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K)
    (power : ℕ) : Submodule K (G → K) :=
  Submodule.span K
    (Set.range (matrixDetLocalizedOrbitFunction
      G polynomial power))

omit [Infinite K] in
/-- The localised orbit space lies in the image of the polynomial orbit space. -/
theorem matrixDetLocalizedOrbitSpace_le_polynomialImage
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K)
    (power : ℕ) :
    matrixDetLocalizedOrbitSpace G polynomial power ≤
      (matrixPolynomialFunctionOrbitSpace G polynomial).map
        (matrixDetLocalization G power) := by
  apply Submodule.span_le.mpr
  rintro function ⟨right, rfl⟩
  rw [matrixDetLocalizedOrbitFunction_eq]
  apply Submodule.smul_mem
  apply Submodule.mem_map_of_mem
  exact Submodule.subset_span ⟨right, rfl⟩

omit [Infinite K] in
/-- The orbit space of a determinant-localized polynomial is finite-dimensional. -/
theorem matrixDetLocalizedOrbitSpace_finiteDimensional
    (G : Subgroup (Matrix X X K)ˣ)
    (polynomial : MvPolynomial (X × X) K)
    (power : ℕ) :
    FiniteDimensional K
      (matrixDetLocalizedOrbitSpace G polynomial power) := by
  letI : FiniteDimensional K
      (matrixPolynomialFunctionOrbitSpace G polynomial) :=
    matrixPolynomialFunctionOrbitSpace_finiteDimensional G polynomial
  exact Submodule.finiteDimensional_of_le
    (matrixDetLocalizedOrbitSpace_le_polynomialImage
      G polynomial power)

end SymPlGH
