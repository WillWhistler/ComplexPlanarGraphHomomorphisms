module

public import SymPlGH.Paper.Section15PiecesChartSignedPQ

/-!
# Trace and unit of a scaled matrix chart
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open scoped Matrix
set_option autoImplicit false

open SymPlGH.Algebra.SuperStar

/-- Trace of the normalized reading and norm of the raw unit. No
hypothesis about the closure of a point is required. -/
theorem chart_dual_letter_trace {X : Type} [Fintype X] {p q r : ℕ}
    (hpq : p + q = r) {Sg : FinSuperStarAlgebra}
    (Φ : PQChart Sg p q) (J : Matrix X (Fin Sg.N) ℂ)
    (hJ : Jᴴ * J = 1) {b : X → ℂ} {c : ℂ} (hu : J *ᵥ Sg.u = c • b) :
    let Ξ := c • (Φ.Φ.symm.toLinearMap ∘ₗ Matrix.mulVecLin Jᴴ)
    (∀ y, (star c * c) * (star b ⬝ᵥ y) = (Ξ y).trace) ∧
      (star c * c) * (star b ⬝ᵥ b) = (r : ℂ) := by
  intro Ξ
  have htr : (Φ.Φ.symm Sg.u).trace = (r : ℂ) := by
    rw [← Φ.one, LinearEquiv.symm_apply_apply, Matrix.trace_one, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, hpq]
  have hf (y : X → ℂ) : (star c * c) * (star b ⬝ᵥ y) = (Ξ y).trace := by
    have hd := Φ.inner_eq 1 (Φ.Φ.symm (Jᴴ *ᵥ y))
    rw [Φ.one, LinearEquiv.apply_symm_apply, Matrix.conjTranspose_one, Matrix.one_mul] at hd
    change _ = (c • Φ.Φ.symm (Jᴴ *ᵥ y)).trace
    rw [Matrix.trace_smul, smul_eq_mul, ← hd, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hu,
      star_smul, smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨hf, (hf b).trans ?_⟩
  change (c • Φ.Φ.symm (Jᴴ *ᵥ b)).trace = _
  rw [← map_smul, ← Matrix.mulVec_smul, ← hu, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  exact htr

/-- Reading the unit on the projected column only costs the range identity. -/
theorem chart_dual_unit {X Y : Type} [Fintype X] [Fintype Y]
    (J : Matrix X Y ℂ) {Q : Matrix X X ℂ} (hQ : J * Jᴴ = Q)
    {v b : X → ℂ} {c : ℂ} {u : Y → ℂ}
    (hu : u = c • (Jᴴ *ᵥ v)) (hb : b = Q *ᵥ v) : J *ᵥ u = c • b := by
  rw [hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQ, hb]

end SymPlGH.Paper.Section15Steps

