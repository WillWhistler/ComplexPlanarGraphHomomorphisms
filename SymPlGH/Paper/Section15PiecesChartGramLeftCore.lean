module

public import SymPlGH.Paper.Section15PiecesChartGramTrace

/-!
# Commutation with the Gram for a self-adjoint left multiplication

A right unit vector for a regular action gives a faithful representation.
Taking adjoints supplies the corresponding left unit. Thus a map commuting
with right multiplication is represented by a single element of the algebra.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix ComplexOrder
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

/-- A Hermitian left multiplication on the chart values passes through the trace pairing. -/
theorem chart_gram_comm_of_left_action (f : (I → ℂ) →ₗ[ℂ] Matrix Y Y ℂ)
    (P : Matrix I I ℂ) (ha : Pᴴ = P)
    (H : Matrix Y Y ℂ) (hH : Hᴴ = H) (h : ∀ a, f (P *ᵥ a) = H * f a) :
    (chartLinMatrix f)ᴴ * chartLinMatrix f * P = P * ((chartLinMatrix f)ᴴ * chartLinMatrix f) := by
  refine Matrix.ext_iff_mulVec.mpr fun b => ?_
  suffices he : ∀ a, star a ⬝ᵥ ((chartLinMatrix f)ᴴ * chartLinMatrix f * P) *ᵥ b =
      star a ⬝ᵥ (P * ((chartLinMatrix f)ᴴ * chartLinMatrix f)) *ᵥ b by
    apply sub_eq_zero.mp
    apply dotProduct_star_self_eq_zero.mp
    rw [dotProduct_sub, he, sub_self]
  intro a
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec b P, Matrix.dotProduct_mulVec _ P,
    ← ha, ← Matrix.star_mulVec, chart_gram_trace, chart_gram_trace, ha, h, h,
    Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]

variable (f : (I → ℂ) →ₗ[ℂ] Matrix Y Y ℂ)
  (L : (I → ℂ) →ₗ[ℂ] Matrix I I ℂ) (u : I → ℂ)
  (m : (I → ℂ) → (I → ℂ) → (I → ℂ)) (s : (I → ℂ) → (I → ℂ))
  (hf_mul : ∀ a b, f a * f b = f (m a b)) (hf_star : ∀ a, (f a)ᴴ = f (s a))
  (hL_mul : ∀ a b, L a * L b = L (m a b)) (hL_star : ∀ a, (L a)ᴴ = L (s a))
  (hu : ∀ a, L a *ᵥ u = a)

include hL_mul hu in
omit [DecidableEq I] in
/-- The unit vector identifies the regular action with the product itself. -/
theorem chart_left_regular_apply (a b : I → ℂ) : L a *ᵥ b = m a b := by
  have h := hu (m a b)
  rwa [← hL_mul, ← Matrix.mulVec_mulVec, hu] at h

include hL_mul hL_star hu in
omit [DecidableEq I] in
/-- A map commuting with right multiplication is itself left multiplication. -/
theorem chart_left_regular_of_product (P : Matrix I I ℂ)
    (hleft : ∀ a b, P *ᵥ m a b = m (P *ᵥ a) b) :
    ∃ z, P = L z := by
  have act := chart_left_regular_apply L u m hL_mul hu
  have hright (a) : L a * L u = L a := by rw [hL_mul, ← act, hu]
  have hunit (b) : m (s u) b = b := by
    have h := congrArg Matrix.conjTranspose (hright (s b))
    rw [Matrix.conjTranspose_mul, ← hL_star b, Matrix.conjTranspose_conjTranspose,
      hL_star, hL_mul] at h
    exact (hu _).symm.trans ((congrArg (fun T => T *ᵥ u) h).trans (hu b))
  refine ⟨P *ᵥ s u, Matrix.ext_iff_mulVec.mpr fun b => ?_⟩
  rw [act, ← hleft, hunit]

include hf_mul hf_star hL_mul hL_star hu in
/-- A Hermitian operator in the regular image commutes with the Gram of every
representation preserving the same multiplication and adjoint. -/
theorem chart_gram_comm_of_multiplier (P : Matrix I I ℂ) (ha : Pᴴ = P)
    (hp : ∃ z, P = L z) :
    (chartLinMatrix f)ᴴ * chartLinMatrix f * P = P * ((chartLinMatrix f)ᴴ * chartLinMatrix f) := by
  obtain ⟨z, rfl⟩ := hp
  have hz : s z = z := by
    rw [← hu (s z), ← hL_star, ha, hu]
  refine chart_gram_comm_of_left_action f (L z) ha (f z) (by rw [hf_star, hz]) fun a => ?_
  rw [chart_left_regular_apply L u m hL_mul hu, hf_mul]

include hf_mul hf_star hL_mul hL_star hu in
/-- One-sided compatibility of a Hermitian map with the product suffices
for commutation with the Gram. -/
theorem chart_gram_comm_of_left (P : Matrix I I ℂ) (ha : Pᴴ = P)
    (hleft : ∀ a b, P *ᵥ m a b = m (P *ᵥ a) b) :
    (chartLinMatrix f)ᴴ * chartLinMatrix f * P = P * ((chartLinMatrix f)ᴴ * chartLinMatrix f) :=
  chart_gram_comm_of_multiplier f L u m s hf_mul hf_star hL_mul hL_star hu P ha
    (chart_left_regular_of_product L u m s hL_mul hL_star hu P hleft)

end SymPlGH.Paper.Section15Steps
