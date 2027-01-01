module

public import SymPlGH.Paper.Section15PiecesChartGramTrace

/-!
# Injectivity from the diagonal of the Gram form
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open scoped Matrix ComplexOrder
set_option autoImplicit false
variable {I K : Type} [Fintype I] [Fintype K]

/-- For injectivity, the Gram form need only be scalar on the diagonal
of the subspace. Its value on one nonzero image excludes the zero scalar. -/
theorem chart_inj_on_diag_scalar (f : (I → ℂ) →ₗ[ℂ] Matrix K K ℂ)
    (D : Submodule ℂ (I → ℂ))
    (hs : ∃ c : ℂ, ∀ v ∈ D, ((f v)ᴴ * f v).trace = c * (star v ⬝ᵥ v))
    (ha : ∃ u ∈ D, f u ≠ 0) : Function.Injective (f.domRestrict D) := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨u,hu,hn⟩ := ha
  have hnz : c ≠ 0 := by
    intro h0
    have h := hc u hu
    rw [h0, zero_mul, ← Matrix.star_vec_dotProduct_vec, dotProduct_star_self_eq_zero] at h
    apply hn
    ext i j
    exact congrFun h (j,i)
  intro a b hab
  have hh : f (a.val - b.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hab
  have h := hc _ (D.sub_mem a.property b.property)
  rw [hh, Matrix.mul_zero, Matrix.trace_zero] at h
  exact Subtype.ext (sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
    ((mul_eq_zero.mp h.symm).resolve_left hnz)))
end SymPlGH.Paper.Section15Steps

