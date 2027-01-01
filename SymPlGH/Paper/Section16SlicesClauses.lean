module

public import SymPlGH.Paper.Section16StarTriangleClauses

/-!
# Lemma 16.2 (the slices of the triangle tensor)

For a symmetric complex Hadamard matrix `H` of order `m` with unit diagonal and entries of absolute
value one, with the triangle tensor `△(a''; a, a') = H(a'', a) H(a'', a') conj H(a, a')` and the slices
`S_a = m^{-1/2} △(·; a, ·)` (`slice`):

* every slice is unitary (`slice_unitary`);
* `∑_a S_a = √m I` (`sum_slices`);
* the triangle tensor is symmetric in its base (`triangleTensor_symm`);
* consequently `S_a e_{a'} = S_{a'} e_a` (`slice_mulVec_single`) and `S_a 1 = √m e_a`
  (`slice_mulVec_ones`).

`slices_printed` collects the lemma.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StarTriangle

open scoped BigOperators Matrix

variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}

/-- The triangle tensor `△(a''; a, a') = H(a'', a) H(a'', a') conj H(a, a')`. -/
def triangleTensor (H : Matrix (Fin m) (Fin m) ℂ) (a'' a a' : Fin m) : ℂ :=
  H a'' a * H a'' a' * star (H a a')

variable (symm : ∀ a b, H a b = H b a) (diag : ∀ a, H a a = 1) (unit : ∀ a b, ‖H a b‖ = 1)
  (had : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))

include symm in
/-- The triangle tensor is symmetric in its base. -/
theorem triangleTensor_symm (a'' a a' : Fin m) :
    triangleTensor H a'' a a' = triangleTensor H a'' a' a := by
  simp only [triangleTensor, symm a a']
  ring

include symm in
/-- `S_a e_{a'} = S_{a'} e_a`. -/
theorem slice_mulVec_single (a a' : Fin m) :
    slice H a *ᵥ Pi.single a' 1 = slice H a' *ᵥ Pi.single a 1 := by
  funext a''
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, slice, Matrix.of_apply]
  rw [symm a a']
  ring

include diag had in
/-- `S_a 1 = √m e_a`. -/
theorem slice_mulVec_ones (hm0 : 0 < m) (a : Fin m) :
    slice H a *ᵥ (fun _ => 1) = rootOrder m • Pi.single a 1 := by
  funext a''
  have hh := congrFun (congrFun had a'') a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hh
  simp only [Matrix.mulVec, dotProduct, slice, Matrix.of_apply, mul_one, Pi.smul_apply,
    smul_eq_mul]
  have e : ∑ a', (rootOrder m)⁻¹ * (H a'' a * H a'' a' * star (H a a')) =
      (rootOrder m)⁻¹ * H a'' a * ∑ a', H a'' a' * star (H a a') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, hh]
  have := rootOrder_ne_zero hm0
  by_cases hx : a'' = a
  · subst hx; rw [diag, ← rootOrder_sq m]; simp; field_simp
  · simp [hx]

include unit had in
/-- Every slice is unitary. -/
theorem slice_unitary (hm0 : 0 < m) (a : Fin m) :
    slice H a * (slice H a)ᴴ = 1 ∧ (slice H a)ᴴ * slice H a = 1 := by
  have hunit : ∀ x y, H x y * star (H x y) = 1 := fun x y => mul_star_of_norm (unit x y)
  have h1 : slice H a * (slice H a)ᴴ = 1 := by
    ext x y
    have hh := congrFun (congrFun had x) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hh
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slice, Matrix.of_apply, star_mul',
      star_inv₀, star_rootOrder, star_star, Matrix.one_apply]
    have e : ∀ a', (rootOrder m)⁻¹ * (H x a * H x a' * star (H a a')) *
        ((rootOrder m)⁻¹ * (star (H y a) * star (H y a') * H a a')) =
        ((rootOrder m)⁻¹ * (rootOrder m)⁻¹ * (H x a * star (H y a))) *
          (H x a' * star (H y a') * (H a a' * star (H a a'))) := fun a' => by ring
    simp_rw [e, hunit, mul_one, ← Finset.mul_sum, hh, rootOrder_inv_mul_inv hm0]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    by_cases hxy : x = y
    · subst hxy; rw [hunit]; simp [hm']
    · simp [hxy]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

include symm diag unit had in
/-- **Lemma 16.2**: every slice is unitary, `∑_a S_a = √m I`, the triangle tensor is symmetric in
its base; consequently `S_a e_{a'} = S_{a'} e_a` and `S_a 1 = √m e_a`. -/
theorem slices_printed (hm0 : 0 < m) :
    (∀ a, slice H a * (slice H a)ᴴ = 1 ∧ (slice H a)ᴴ * slice H a = 1) ∧
    ∑ a, slice H a = rootOrder m • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
    (∀ a'' a a', triangleTensor H a'' a a' = triangleTensor H a'' a' a) ∧
    (∀ a a', slice H a *ᵥ Pi.single a' 1 = slice H a' *ᵥ Pi.single a 1) ∧
    (∀ a, slice H a *ᵥ (fun _ => 1) = rootOrder m • Pi.single a 1) :=
  ⟨slice_unitary unit had hm0, sum_slices symm diag had hm0, triangleTensor_symm symm,
    slice_mulVec_single symm, slice_mulVec_ones diag had hm0⟩

end SymPlGH.Paper.StarTriangle
