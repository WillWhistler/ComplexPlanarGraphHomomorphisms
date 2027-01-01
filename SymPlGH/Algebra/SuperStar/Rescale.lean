module

public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra
public import SymPlGH.Algebra.SuperStar.SeparabilityTensor

/-!
# Rescaling the trace of a finite `*`-superalgebra

See Section 15.

The same algebra with the trace multiplied by `c²` (`c` real, nonzero) has orthonormal coordinates
`c x`: the product becomes `c⁻¹ m`, the unit `c u`, the star and the parity are unchanged
(`FinSuperStarAlgebra.rescale`). Graded simplicity does not change (`gradedSimple_rescale`).
`standardize` chooses `c` so that the trace is standard, `τ(1)² = N`: a special product (`m mᴴ = 1`)
has `τ(1) = N`, and the standard trace is the one for which the graded tensor product of two algebras
acts unitarily on their bimodule (`trace_unit_of_standard`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

namespace FinSuperStarAlgebra

variable (A : FinSuperStarAlgebra)

/-- **The algebra with its trace multiplied by `c²`**, in the orthonormal coordinates `c x`. -/
def rescale (c : ℝ) (hc : c ≠ 0) : FinSuperStarAlgebra where
  N := A.N
  γ := A.γ
  m := ((c : ℂ)⁻¹) • A.m
  u := (c : ℂ) • A.u
  st := A.st
  γ_invol := A.γ_invol
  γ_herm := A.γ_herm
  assoc x y z := by
    have h := A.assoc x y z
    simp only [smul_mulVec, vecTensor_smul_left, vecTensor_smul_right, mulVec_smul, h]
  unit_left x := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    rw [vecTensor_smul_left, smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ hc', one_smul,
      A.unit_left]
  unit_right x := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    rw [vecTensor_smul_right, smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ hc', one_smul,
      A.unit_right]
  even x y := by rw [smul_mulVec, mulVec_smul, A.even, smul_mulVec]
  star_mul x y := by
    rw [smul_mulVec, star_smul, mulVec_smul, A.star_mul, smul_mulVec]
    congr 1
    simp [Complex.conj_ofReal]
  star_star := A.star_star
  star_even := A.star_even
  trace x y := by
    simp only [smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, A.trace x y]
  form x y := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    simp only [smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, A.form x y, smul_eq_mul]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    rw [← mul_assoc, inv_mul_cancel₀ hc', one_mul]

variable {A}

/-- The multiplication of the rescaled algebra is the original multiplication scaled by `c⁻¹`. -/
theorem rescale_mul (c : ℝ) (hc : c ≠ 0) (x y : Fin A.N → ℂ) :
    (A.rescale c hc).mul x y = ((c : ℂ)⁻¹) • A.mul x y := by
  show (((c : ℂ)⁻¹) • A.m) *ᵥ vecTensor x y = _
  rw [smul_mulVec]
  rfl

/-- The unit of the rescaled algebra is `c` times the original unit. -/
theorem rescale_u (c : ℝ) (hc : c ≠ 0) : (A.rescale c hc).u = (c : ℂ) • A.u := rfl

/-- Rescaling does not change the superstar. -/
theorem rescale_sstar (c : ℝ) (hc : c ≠ 0) (x : Fin A.N → ℂ) : (A.rescale c hc).sstar x = A.sstar x := rfl

/-- Rescaling does not change the dimension. -/
theorem rescale_N (c : ℝ) (hc : c ≠ 0) : (A.rescale c hc).N = A.N := rfl

/-- Rescaling by `c` multiplies the trace of the unit by `c ^ 2`. -/
theorem rescale_τ_u (c : ℝ) (hc : c ≠ 0) : (A.rescale c hc).τ (A.rescale c hc).u = (c : ℂ) ^ 2 * A.τ A.u := by
  show star ((c : ℂ) • A.u) ⬝ᵥ ((c : ℂ) • A.u) = (c : ℂ) ^ 2 * (star A.u ⬝ᵥ A.u)
  have hs : star (c : ℂ) = c := Complex.conj_ofReal c
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hs]
  ring

/-- **Rescaling the trace keeps graded simplicity.** -/
theorem gradedSimple_rescale (c : ℝ) (hc : c ≠ 0) (hA : A.GradedSimple) : (A.rescale c hc).GradedSimple := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  intro I hl hr hγ
  refine hA I (fun x hx y => ?_) (fun x hx y => ?_) hγ
  · have e : A.mul y x = (c : ℂ) • (A.rescale c hc).mul y x := by
      show A.mul y x = (c : ℂ) • ((((c : ℂ)⁻¹) • A.m) *ᵥ vecTensor y x)
      rw [smul_mulVec, smul_smul, mul_inv_cancel₀ hc', one_smul]
      rfl
    rw [e]
    exact I.smul_mem _ (hl x hx y)
  · have e : A.mul x y = (c : ℂ) • (A.rescale c hc).mul x y := by
      show A.mul x y = (c : ℂ) • ((((c : ℂ)⁻¹) • A.m) *ᵥ vecTensor x y)
      rw [smul_mulVec, smul_smul, mul_inv_cancel₀ hc', one_smul]
      rfl
    rw [e]
    exact I.smul_mem _ (hr x hx y)

/-- The trace of the unit is the squared length of the unit. -/
theorem τ_u_eq : A.τ A.u = ((∑ i, ‖A.u i‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_real A.u
  change A.τ A.u = _ at h
  exact h

/-- In a nonzero algebra the unit has positive squared norm. -/
theorem sum_normSq_u_pos (hN : A.N ≠ 0) : 0 < ∑ i, ‖A.u i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (u_ne_zero hN)
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖A.u i‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

variable (A) in
/-- The scale making the trace standard. -/
def standardScale : ℝ := if A.N = 0 then 1 else Real.sqrt (Real.sqrt A.N / ∑ i, ‖A.u i‖ ^ 2)

/-- The standardising scale of a finite `*`-superalgebra is nonzero. -/
theorem standardScale_ne_zero : A.standardScale ≠ 0 := by
  unfold standardScale
  split_ifs with hN
  · exact one_ne_zero
  · have hN' : (0 : ℝ) < A.N := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact (Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hN') (sum_normSq_u_pos hN))).ne'

variable (A) in
/-- **The algebra with its standard trace**, `τ(1)² = N`. -/
def standardize : FinSuperStarAlgebra := A.rescale A.standardScale standardScale_ne_zero

/-- The standardised multiplication is the original one divided by the standard scale. -/
theorem standardize_mul (x y : Fin A.N → ℂ) :
    A.standardize.mul x y = ((A.standardScale : ℂ)⁻¹) • A.mul x y :=
  rescale_mul _ _ x y

/-- Standardising does not change the grading. -/
theorem standardize_γ : A.standardize.γ = A.γ := rfl

/-- The standardised algebra has the standard trace. -/
theorem standard_standardize : A.standardize.Standard := by
  unfold Standard standardize
  rw [rescale_τ_u, rescale_N, τ_u_eq]
  unfold standardScale
  split_ifs with hN
  · simp [hN]
  · have ht := sum_normSq_u_pos hN
    have hN' : (0 : ℝ) ≤ A.N := Nat.cast_nonneg _
    have hc : Real.sqrt (Real.sqrt A.N / ∑ i, ‖A.u i‖ ^ 2) ^ 2 * ∑ i, ‖A.u i‖ ^ 2 = Real.sqrt A.N := by
      rw [Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) ht.le), div_mul_cancel₀ _ ht.ne']
    have : ((Real.sqrt (Real.sqrt A.N / ∑ i, ‖A.u i‖ ^ 2) : ℂ) ^ 2 * ((∑ i, ‖A.u i‖ ^ 2 : ℝ) : ℂ)) =
        ((Real.sqrt A.N : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hc]
    rw [this, ← Complex.ofReal_pow, Real.sq_sqrt hN']
    simp

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
