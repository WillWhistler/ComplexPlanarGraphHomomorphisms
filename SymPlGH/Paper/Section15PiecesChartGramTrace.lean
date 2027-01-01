module

public import SymPlGH.Paper.Section15PiecesChartGramMap

/-!
# Scalar action and the Hilbert–Schmidt form of a chart
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open scoped Matrix
set_option autoImplicit false
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

/-- Matrix coefficients of the Gram are the Hilbert--Schmidt pairings, also
on arbitrary vectors in the domain. -/
theorem chart_gram_trace (f : (I → ℂ) →ₗ[ℂ] Matrix K K ℂ)
    (a b : I → ℂ) :
    star a ⬝ᵥ ((chartLinMatrix f)ᴴ * chartLinMatrix f) *ᵥ b = ((f a)ᴴ * f b).trace := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    ← chartLinMatrix_apply f a, ← chartLinMatrix_apply f b]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, readChartMatrix, Matrix.of_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_comm

omit [DecidableEq I] in
/-- The scalar action of the Gram on a subspace is determined by one
nonzero vector there whose norm is preserved. -/
theorem chart_scalar_fix (G : Matrix I I ℂ) (D : Submodule ℂ (I → ℂ))
    (hs : ∃ c : ℂ, ∀ v ∈ D, G *ᵥ v = c • v)
    (u : I → ℂ) (hu : u ∈ D) (hne : star u ⬝ᵥ u ≠ 0)
    (h : star u ⬝ᵥ G *ᵥ u = star u ⬝ᵥ u) :
    ∀ v ∈ D, G *ᵥ v = v := by
  obtain ⟨c,hc⟩ := hs
  rw [hc u hu, dotProduct_smul, smul_eq_mul] at h
  have h1 : c = 1 := mul_right_cancel₀ hne (h.trans (one_mul _).symm)
  intro v hv
  rw [hc v hv, h1, one_smul]
end SymPlGH.Paper.Section15Steps

