module

public import SymPlGH.Core.Matrix.MatrixDetLocalizedOrbit
public import SymPlGH.Core.Matrix.MatrixDeterminantPolynomial

/-!
# Determinant-localized coordinate functions on matrix groups

Functions on a subgroup of `GL_n(K)` represented by `p / det^m`
form a `K`-subalgebra of all functions on its rational points.
Every such function has a finite-dimensional right-translation
orbit. These are point-set coordinate-ring facts; no claim that
invariants separate a closed normal subgroup is made here.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K] [Infinite K]
  [Fintype X] [DecidableEq X]

/-- A function on rational matrix-group points represented by a
polynomial divided by a power of the determinant. -/
def MatrixDetLocalizedRepresentable
    (G : Subgroup (Matrix X X K)ˣ) (function : G → K) : Prop :=
  ∃ polynomial : MvPolynomial (X × X) K,
    ∃ power : ℕ,
      ∀ g : G, function g =
        MvPolynomial.eval
          (matrixCoordinates (g.1 : Matrix X X K)) polynomial /
          ((g.1 : Matrix X X K).det ^ power)

omit [Infinite K] in
private theorem det_ne_zero (G : Subgroup (Matrix X X K)ˣ)
    (g : G) : ((g.1 : Matrix X X K).det) ≠ 0 := by
  simpa only [eval_matrixDeterminantPolynomial] using
    eval_matrixDeterminantPolynomial_ne_zero (u := g.1)

omit [Infinite K] in
private theorem sum_fraction_identity
    (a b determinant : K) (first second : ℕ)
    (hdet : determinant ≠ 0) :
    a / determinant ^ first + b / determinant ^ second =
      (a * determinant ^ second +
        b * determinant ^ first) /
        determinant ^ (first + second) := by
  rw [pow_add]
  field_simp [pow_ne_zero _ hdet]

omit [Infinite K] in
private theorem product_fraction_identity
    (a b determinant : K) (first second : ℕ)
    (hdet : determinant ≠ 0) :
    (a / determinant ^ first) * (b / determinant ^ second) =
      (a * b) / determinant ^ (first + second) := by
  rw [pow_add]
  field_simp [pow_ne_zero _ hdet]

omit [Infinite K] in
/-- Sums of determinant-localized regular functions are determinant-localized regular. -/
theorem MatrixDetLocalizedRepresentable.add
    (G : Subgroup (Matrix X X K)ˣ)
    {first second : G → K}
    (hfirst : MatrixDetLocalizedRepresentable G first)
    (hsecond : MatrixDetLocalizedRepresentable G second) :
    MatrixDetLocalizedRepresentable G (first + second) := by
  obtain ⟨p, m, hp⟩ := hfirst
  obtain ⟨q, n, hq⟩ := hsecond
  let determinantPolynomial : MvPolynomial (X × X) K :=
    matrixDeterminantPolynomial
  refine ⟨p * determinantPolynomial ^ n +
      q * determinantPolynomial ^ m, m + n, ?_⟩
  intro g
  simp only [Pi.add_apply, hp g, hq g, map_add, map_mul,
    map_pow, show MvPolynomial.eval
        (matrixCoordinates (g.1 : Matrix X X K))
        determinantPolynomial =
        (g.1 : Matrix X X K).det from
      eval_matrixDeterminantPolynomial _]
  exact sum_fraction_identity _ _ _ _ _ (det_ne_zero G g)

omit [Infinite K] in
/-- Products of determinant-localized regular functions are determinant-localized regular. -/
theorem MatrixDetLocalizedRepresentable.mul
    (G : Subgroup (Matrix X X K)ˣ)
    {first second : G → K}
    (hfirst : MatrixDetLocalizedRepresentable G first)
    (hsecond : MatrixDetLocalizedRepresentable G second) :
    MatrixDetLocalizedRepresentable G (first * second) := by
  obtain ⟨p, m, hp⟩ := hfirst
  obtain ⟨q, n, hq⟩ := hsecond
  refine ⟨p * q, m + n, ?_⟩
  intro g
  simp only [Pi.mul_apply, hp g, hq g, map_mul]
  exact product_fraction_identity _ _ _ _ _ (det_ne_zero G g)

omit [Infinite K] in
/-- Constant functions are determinant-localized regular. -/
theorem MatrixDetLocalizedRepresentable.constant
    (G : Subgroup (Matrix X X K)ˣ) (scalar : K) :
    MatrixDetLocalizedRepresentable G
      (fun _ => scalar) := by
  refine ⟨MvPolynomial.C scalar, 0, ?_⟩
  intro g
  simp

/-- The image of the determinant-localized polynomial coordinate
ring inside all `K`-valued functions on `G`. -/
noncomputable def matrixDetLocalizedRegularAlgebra
    (G : Subgroup (Matrix X X K)ˣ) : Subalgebra K (G → K) where
  carrier := {function | MatrixDetLocalizedRepresentable G function}
  zero_mem' := by
    change MatrixDetLocalizedRepresentable G (fun _ => 0)
    exact MatrixDetLocalizedRepresentable.constant G 0
  one_mem' := by
    change MatrixDetLocalizedRepresentable G (fun _ => 1)
    exact MatrixDetLocalizedRepresentable.constant G 1
  add_mem' := by
    intro first second hfirst hsecond
    exact hfirst.add G hsecond
  mul_mem' := by
    intro first second hfirst hsecond
    exact hfirst.mul G hsecond
  algebraMap_mem' := by
    intro scalar
    change MatrixDetLocalizedRepresentable G (fun _ => scalar)
    exact MatrixDetLocalizedRepresentable.constant G scalar

omit [Infinite K] in
/-- Each matrix-coordinate function belongs to the regular
function algebra. -/
theorem matrixCoordinateFunction_mem_regularAlgebra
    (G : Subgroup (Matrix X X K)ˣ)
    (row column : X) :
    (fun g : G => (g.1 : Matrix X X K) row column) ∈
      matrixDetLocalizedRegularAlgebra G := by
  change MatrixDetLocalizedRepresentable G _
  refine ⟨MvPolynomial.X (row, column), 0, ?_⟩
  intro g
  simp [matrixCoordinates]

omit [Infinite K] in
/-- The inverse determinant belongs to the regular function
algebra. -/
theorem matrixInverseDetFunction_mem_regularAlgebra
    (G : Subgroup (Matrix X X K)ˣ) :
    (fun g : G => ((g.1 : Matrix X X K).det)⁻¹) ∈
      matrixDetLocalizedRegularAlgebra G := by
  change MatrixDetLocalizedRepresentable G _
  refine ⟨1, 1, ?_⟩
  intro g
  simp

omit [Infinite K] in
/-- Every represented regular function has a finite-dimensional
span of right translates, realized by the orbit space already
constructed above. -/
theorem MatrixDetLocalizedRepresentable.finite_right_orbit
    (G : Subgroup (Matrix X X K)ˣ)
    {function : G → K}
    (hfunction : MatrixDetLocalizedRepresentable G function) :
    ∃ space : Submodule K (G → K),
      FiniteDimensional K space ∧
      ∀ right : G,
        matrixFunctionRightTranslate G right function ∈ space := by
  obtain ⟨polynomial, power, hrep⟩ := hfunction
  refine ⟨matrixDetLocalizedOrbitSpace G polynomial power,
    matrixDetLocalizedOrbitSpace_finiteDimensional
      G polynomial power, ?_⟩
  intro right
  have horbit : matrixFunctionRightTranslate G right function =
      matrixDetLocalizedOrbitFunction
        G polynomial power right := by
    funext left
    change function (left * right) = _
    exact hrep (left * right)
  rw [horbit]
  exact Submodule.subset_span ⟨right, rfl⟩

end SymPlGH
