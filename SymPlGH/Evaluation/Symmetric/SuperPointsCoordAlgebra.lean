module

public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints
public import SymPlGH.Evaluation.Symmetric.FermionQueerFibre
public import SymPlGH.Algebra.SuperStar.FrobeniusCoords

/-!
# The coordinate superalgebra of super points

See Lemmas 15.17, 17.16 and 17.27: use the normalized product `sqrt(r) mu` and unit `eta/sqrt(r)` on `N`; `a ↦ a_b` is
an isomorphism of superalgebras with involution from `N_cat` onto the fibre (the standardness lemma).

Let orthonormal even and odd points `U`, `V` carry a superalgebra in coordinates `M`, `e` (`SuperPoints`), and let the
rescaled coordinates `s M`, `s⁻¹ e` form a special dagger Frobenius matrix algebra (`specialDaggerFrobeniusMatrix`)
whose unit has squared norm the dimension. Then the counit is an ordinary trace (`frob_trace_of_unitNorm`), the sign
matrix of the parity of the points is a self-adjoint involution respecting the product and fixing the unit
(`parity_mul`, `parity_unit`), and the coordinates are a finite `*`-superalgebra (`SuperPoints.coordAlgebra`). In the
coordinates of the points its product is `s M`, its parity is the sign of the points and its unit is `s⁻¹ e`; the
coefficients `M` are supported on the patterns of parities with `π a + π b = π k`, the unit coefficients vanish on the
odd points, and the even block of `s M` is the product of the superalgebra on the even coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn)
open scoped Kronecker

universe u v

section Parity

variable {m m' n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n)

/-- **The sign matrix of the parity of the points is an involution.** -/
theorem coordParity_mul_coordParity : coordParity eqv * coordParity eqv = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  exact SymPlGH.Algebra.Super.sgn_mul_self _

/-- **The sign matrix of the parity of the points is self-adjoint.** -/
theorem coordParity_conjTranspose : (coordParity eqv)ᴴ = coordParity eqv := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  simp only [Pi.star_apply, sgn]
  split_ifs <;> simp

end Parity

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {m m' : ℕ}

namespace SuperPoints

variable {dK : MonoidalDagger K} {f W : K} {ε : f ⊗ f ≅ 𝟙_ K} {Pr : W ⟶ W} {U : Fin m → (𝟙_ K ⟶ W)}
  {V : Fin m' → (f ⟶ W)} {μ : W ⊗ W ⟶ W} {η : 𝟙_ K ⟶ W} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  {e : Fin m ⊕ Fin m' → ℂ} (hP : SuperPoints dK ε Pr U V μ η M e)

include hP in
/-- **The coefficients of the products respect the parities**: `M a b k ≠ 0` only when `π a + π b = π k`. -/
theorem coeff_shape (a b k : Fin m ⊕ Fin m') (h : M a b k ≠ 0) :
    GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k := by
  rw [hP.shapeM] at h
  rcases a with a | a <;> rcases b with b | b <;> rcases k with k | k <;>
    first
    | exact absurd rfl h
    | (simp only [GeneratedReading.ptPar, Sum.elim_inl, Sum.elim_inr]; decide)

include hP in
/-- **The unit coefficients vanish on the odd points.** -/
theorem unit_odd (j : Fin m') : e (.inr j) = 0 := by
  have h := congrFun hP.shapeE (.inr j)
  simpa using h

include hP in
/-- **The coordinate parity respects the rescaled product.** -/
theorem coordParity_mul {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ) :
    coordParity eqv * coordMul eqv s M = coordMul eqv s M * (coordParity eqv ⊗ₖ coordParity eqv) :=
  hP.parity_mul eqv s

include hP in
/-- **The coordinate parity fixes the rescaled unit.** -/
theorem coordParity_unit {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ) :
    coordParity eqv *ᵥ coordUnit eqv s e = coordUnit eqv s e :=
  hP.parity_unit eqv s

variable {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ)
  (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
  (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n)

/-- **The coordinate superalgebra of the super points** (Lemma 17.16 and Section 15): the rescaled
coordinates `s M`, `s⁻¹ e` with the sign of the parity of the points, when they form a special dagger Frobenius matrix
algebra whose unit has squared norm the dimension (so that the counit is an ordinary trace). -/
abbrev coordAlgebra : FinSuperStarAlgebra :=
  ofFrobenius (coordMul eqv s M) (coordUnit eqv s e) (coordParity eqv) laws (coordParity_mul_coordParity eqv)
    (coordParity_conjTranspose eqv) (hP.coordParity_mul eqv s) (hP.coordParity_unit eqv s)
    (frob_trace_of_unitNorm laws hn)

/-- The coordinate superalgebra of the super points has the number of points as its dimension. -/
theorem coordAlgebra_N : (hP.coordAlgebra eqv s laws hn).N = n := rfl

/-- **The numbering of the points by the coordinates of the superalgebra.** -/
abbrev coordEquiv : Fin m ⊕ Fin m' ≃ Fin (hP.coordAlgebra eqv s laws hn).N := eqv

/-- **The product of the coordinate superalgebra in the coordinates of the points** is `s M`. -/
theorem coordAlgebra_mul (x y : Fin n → ℂ) (k : Fin m ⊕ Fin m') :
    (hP.coordAlgebra eqv s laws hn).mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b) :=
  ofFrobenius_mul_coords eqv s M e laws (coordParity_mul_coordParity eqv) (coordParity_conjTranspose eqv)
    (hP.coordParity_mul eqv s) (hP.coordParity_unit eqv s) (frob_trace_of_unitNorm laws hn) x y k

/-- **The parity of the coordinate superalgebra in the coordinates of the points** is the sign of the points. -/
theorem coordAlgebra_γ (x : Fin n → ℂ) (k : Fin m ⊕ Fin m') :
    ((hP.coordAlgebra eqv s laws hn).γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar k) * x (eqv k) :=
  diagonal_parity_coords eqv x k

/-- **The unit of the coordinate superalgebra in the coordinates of the points** is `s⁻¹ e`. -/
theorem coordAlgebra_u (k : Fin m ⊕ Fin m') : (hP.coordAlgebra eqv s laws hn).u (eqv k) = s⁻¹ * e k := by
  show s⁻¹ * e (eqv.symm (eqv k)) = _
  rw [Equiv.symm_apply_apply]

/-- **The product of the coordinate superalgebra is special.** -/
theorem coordAlgebra_special :
    (hP.coordAlgebra eqv s laws hn).m * (hP.coordAlgebra eqv s laws hn).mᴴ = 1 :=
  laws.special

/-- **The even block of the rescaled coefficients is the product of the coordinate superalgebra on the even
coordinates.** -/
theorem coordAlgebra_even_mul (k a b : Fin m) :
    s • M (.inl a) (.inl b) (.inl k) =
      (hP.coordAlgebra eqv s laws hn).m (eqv (.inl k)) (eqv (.inl a), eqv (.inl b)) := by
  show s • M (.inl a) (.inl b) (.inl k) =
    s * M (eqv.symm (eqv (.inl a))) (eqv.symm (eqv (.inl b))) (eqv.symm (eqv (.inl k)))
  simp only [Equiv.symm_apply_apply, smul_eq_mul]

/-- **The star of the coordinate superalgebra in the coordinates of the points** is `s̄/s` times the cup
coordinates over the even points. -/
theorem coordAlgebra_sstar (x : Fin n → ℂ) (a : Fin m ⊕ Fin m') :
    (hP.coordAlgebra eqv s laws hn).sstar x (eqv a) =
      (star s * s⁻¹) * ∑ b, (∑ k, e (.inl k) * star (M a b (.inl k))) * star (x (eqv b)) :=
  ofFrobenius_sstar_coords_even eqv s M e laws (coordParity_mul_coordParity eqv) (coordParity_conjTranspose eqv)
    (hP.coordParity_mul eqv s) (hP.coordParity_unit eqv s) (frob_trace_of_unitNorm laws hn) hn hP.unit_odd x a

end SuperPoints

end SymPlGH.Evaluation.Symmetric
