module

public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard
public import SymPlGH.Algebra.Super.Sign

/-!
# The product, parity and star of a coordinate Frobenius superalgebra in point coordinates

Section 17 (the normalized product `sqrt(r) mu` and unit `eta/sqrt(r)` on `N`, and the cup coordinates).

For coefficients `M`, `e` on even and odd points numbered by `eqv`, the finite `*`-superalgebra `ofFrobenius` of the
rescaled coordinates `s M`, `s⁻¹ e` has, in the coordinates of the points, the product `s M`
(`ofFrobenius_mul_coords`), the parity of the diagonal sign matrix (`diagonal_parity_coords`), and, when its unit has
squared norm the dimension, the star `s̄/s` times the cup coordinates `Σ_k e_k M̄(a, b, k)`
(`ofFrobenius_sstar_coords`): the hypotheses `hmulA`, `hγ`, `hst` of the corners of the strand at super points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperStar

open Matrix SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (sgn)
open scoped BigOperators Kronecker

variable {m m' n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ) (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ)
  (e : Fin m ⊕ Fin m' → ℂ)

/-- The rescaled structure constants numbered by `Fin n`. -/
abbrev coordMul : Matrix (Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k)

/-- The rescaled unit coordinates numbered by `Fin n`. -/
abbrev coordUnit : Fin n → ℂ := fun k => s⁻¹ * e (eqv.symm k)

/-- The diagonal sign matrix of the parity of the points numbered by `Fin n`. -/
abbrev coordParity : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k => sgn (Sum.elim (fun _ => 0) (fun _ => 1) (eqv.symm k))

variable {γ : Matrix (Fin n) (Fin n) ℂ}
  (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
  (hγγ : γ * γ = 1) (hγh : γᴴ = γ) (hγM : γ * coordMul eqv s M = coordMul eqv s M * (γ ⊗ₖ γ))
  (hγu : γ *ᵥ coordUnit eqv s e = coordUnit eqv s e)
  (htr : ∀ x y, star (coordUnit eqv s e) ⬝ᵥ (coordMul eqv s M *ᵥ vecTensor x y) =
    star (coordUnit eqv s e) ⬝ᵥ (coordMul eqv s M *ᵥ vecTensor y x))

/-- **The product in the coordinates of the points.** -/
theorem ofFrobenius_mul_coords (x y : Fin n → ℂ) (k : Fin m ⊕ Fin m') :
    (ofFrobenius (coordMul eqv s M) (coordUnit eqv s e) γ laws hγγ hγh hγM hγu htr).mul x y (eqv k) =
      ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b) := by
  show (coordMul eqv s M *ᵥ vecTensor x y) (eqv k) = _
  rw [mulVec, dotProduct, Fintype.sum_prod_type, ← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, vecTensor]
  ring

/-- **The parity in the coordinates of the points.** -/
theorem diagonal_parity_coords (x : Fin n → ℂ) (k : Fin m ⊕ Fin m') :
    (coordParity eqv *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k) := by
  rw [mulVec_diagonal, Equiv.symm_apply_apply]

include laws in
/-- **The star in the coordinates of the points** is `s̄/s` times the cup coordinates, for a unit of squared norm the
dimension. -/
theorem ofFrobenius_sstar_coords (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (x : Fin n → ℂ)
    (a : Fin m ⊕ Fin m') :
    (ofFrobenius (coordMul eqv s M) (coordUnit eqv s e) γ laws hγγ hγh hγM hγu htr).sstar x (eqv a) =
      (star s * s⁻¹) * ∑ b, (∑ k, e k * star (M a b k)) * star (x (eqv b)) := by
  show (frobSt (coordMul eqv s M) (coordUnit eqv s e) *ᵥ star x) (eqv a) = _
  rw [mulVec, dotProduct, ← Equiv.sum_comp eqv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [frobSt_symm_of_unitNorm laws hn, ← cup_eq_frobSt]
  simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply, Pi.star_apply]
  rw [← Equiv.sum_comp eqv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.symm_apply_apply, star_mul', coordUnit]
  ring

include laws in
/-- **The star in the coordinates of the points, with even unit coordinates**: the cup coordinates run over the even
points only. -/
theorem ofFrobenius_sstar_coords_even (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n)
    (hE : ∀ j, e (.inr j) = 0) (x : Fin n → ℂ) (a : Fin m ⊕ Fin m') :
    (ofFrobenius (coordMul eqv s M) (coordUnit eqv s e) γ laws hγγ hγh hγM hγu htr).sstar x (eqv a) =
      (star s * s⁻¹) * ∑ b, (∑ k, e (.inl k) * star (M a b (.inl k))) * star (x (eqv b)) := by
  rw [ofFrobenius_sstar_coords eqv s M e laws hγγ hγh hγM hγu htr hn]
  simp only [Fintype.sum_sum_type, hE, zero_mul, Finset.sum_const_zero, add_zero]

end SymPlGH.Algebra.SuperStar
