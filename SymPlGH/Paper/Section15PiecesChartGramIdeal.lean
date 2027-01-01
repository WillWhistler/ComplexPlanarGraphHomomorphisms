module

public import SymPlGH.Paper.Section15PiecesChartGramMap

/-!
# The projection of a chart onto a summand of the word algebra

The kernel of the chart is an ideal closed under the adjoint. Its orthogonal
complement is characterized by annihilation on the left by that ideal.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix ComplexOrder
set_option autoImplicit false

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

/-- A scalar Gram projection of a multiplicative chart respecting adjoints
commutes with right multiplication and with the adjoint, provided the source
has a regular matrix representation preserving the adjoint. -/
theorem chart_gram_ideal (f : (I → ℂ) →ₗ[ℂ] Matrix Y Y ℂ)
    (L : (I → ℂ) →ₗ[ℂ] Matrix I I ℂ) (u : I → ℂ)
    (m : (I → ℂ) → (I → ℂ) → (I → ℂ)) (s : (I → ℂ) → (I → ℂ))
    (hf_mul : ∀ a b, f a * f b = f (m a b)) (hf_star : ∀ a, (f a)ᴴ = f (s a))
    (hL_mul : ∀ a b, L a * L b = L (m a b)) (hL_star : ∀ a, (L a)ᴴ = L (s a))
    (hu : ∀ a, L a *ᵥ u = a)
    (P : Matrix I I ℂ) (hi : P * P = P) (ha : Pᴴ = P)
    {c : ℂ} (hc : c ≠ 0) (hg : (chartLinMatrix f)ᴴ * chartLinMatrix f = c • P) :
    (∀ a b, m (P *ᵥ a) b = P *ᵥ m a b) ∧ (∀ a, s (P *ᵥ a) = P *ᵥ s a) := by
  have hm (a b) : m a b = L a *ᵥ b := by
    calc
      _ = L (m a b) *ᵥ u := (hu _).symm
      _ = _ := by rw [← hL_mul, ← Matrix.mulVec_mulVec, hu]
  have hk (v : I → ℂ) : P *ᵥ v = 0 ↔ f v = 0 := by
    have h := Matrix.conjTranspose_mul_self_mulVec_eq_zero (chartLinMatrix f) v
    rw [hg, Matrix.smul_mulVec, smul_eq_zero, or_iff_right hc] at h
    rw [h, ← chartLinMatrix_apply]
    constructor
    · intro hz
      rw [hz]
      rfl
    · intro hz
      funext ⟨i, j⟩
      exact congrFun (congrFun hz i) j
  have hfP (v : I → ℂ) : f (P *ᵥ v) = f v := by
    rw [← sub_eq_zero, ← map_sub, ← hk, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hi, sub_self]
  -- A kernel element acts into the kernel, and so does its adjoint.
  have hzero (k : I → ℂ) (hk₀ : f k = 0) : P * L k = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, ← hm, Matrix.zero_mulVec, hk, ← hf_mul, hk₀, Matrix.zero_mul]
  have hann (k : I → ℂ) (hk₀ : f k = 0) (v) : L k * L (P *ᵥ v) = 0 := by
    have h := congrArg Matrix.conjTranspose (hzero (s k) (by
      rw [← hf_star, hk₀, Matrix.conjTranspose_zero]))
    rw [Matrix.conjTranspose_mul, ha, ← hL_star, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at h
    rw [hL_mul, hm, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec, map_zero]
  -- Among preimages of f y, the vector killed by the kernel on the left is unique.
  have hfixed (x y : I → ℂ) (hxy : f x = f y)
      (h : ∀ k, f k = 0 → L k * L x = 0) : x = P *ᵥ y := by
    have hs : f (s (x - P *ᵥ y)) = 0 := by
      rw [← hf_star, map_sub, hfP, hxy, sub_self, Matrix.conjTranspose_zero]
    have hz : L (x - P *ᵥ y) = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [hL_star, map_sub L x, Matrix.mul_sub, h _ hs, hann _ hs, sub_self]
    apply sub_eq_zero.mp
    exact (hu _).symm.trans (by rw [hz, Matrix.zero_mulVec])
  have hmul (a b) : m (P *ᵥ a) b = P *ᵥ m a b := by
    refine hfixed _ _ (by rw [← hf_mul, ← hf_mul, hfP]) fun k hk₀ => ?_
    rw [← hL_mul, ← Matrix.mul_assoc, hann k hk₀, Matrix.zero_mul]
  refine ⟨hmul, fun a => hfixed _ _ (by rw [← hf_star, ← hf_star, hfP]) ?_⟩
  intro k hk₀
  have hz : P *ᵥ m a (s k) = 0 := by
    rw [hk, ← hf_mul, ← hf_star, hk₀, Matrix.conjTranspose_zero, Matrix.mul_zero]
  rw [← hL_star, ← Matrix.conjTranspose_eq_zero, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hL_star, hL_mul, hmul, hz, map_zero]

end SymPlGH.Paper.Section15Steps
