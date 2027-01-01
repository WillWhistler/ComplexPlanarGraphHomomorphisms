module

public import SymPlGH.Problem.Original.OriginalEdgeStrips

/-!
# Exact comparison of two labelled edge strips

The comparison keeps the longitudinal edge parameter and matches
the two cap intervals by their transverse coordinates. A reflected
comparison exchanges the two half-strips.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {D₀ D₁ : PlaneDrawing G}
variable {U₀ U₁ : V → Set Plane}
variable {C₀ : ∀ v : V, ExactDrawingVertexDisk D₀ v (U₀ v)}
variable {C₁ : ∀ v : V, ExactDrawingVertexDisk D₁ v (U₁ v)}
variable {e : E} {R₀ R₁ : Set Plane}
variable (S₀ : ExactDrawingEdgeStrip C₀ e R₀) (S₁ : ExactDrawingEdgeStrip C₁ e R₁)

/-- A transverse orientation choice in the common longitudinal coordinates. -/
def comparisonScale (reflected : Bool) : ℝ :=
  (if reflected then -1 else 1) * (S₁.width / S₀.width)

/-- The comparison scale has absolute value `S₁.width / S₀.width`. -/
theorem comparisonScale_abs (reflected : Bool) :
    |comparisonScale S₀ S₁ reflected| = S₁.width / S₀.width := by
  have live := div_pos S₁.width_pos S₀.width_pos
  rw [comparisonScale,abs_mul,abs_of_pos live]
  cases reflected <;> norm_num

/-- The comparison scale is nonzero. -/
theorem comparisonScale_ne_zero (reflected : Bool) : comparisonScale S₀ S₁ reflected ≠ 0 := by
  intro zero
  have known := comparisonScale_abs S₀ S₁ reflected
  rw [zero,abs_zero] at known
  exact (div_pos S₁.width_pos S₀.width_pos).ne' known.symm

/-- Ambient comparison with a selected transverse orientation. -/
def compare (reflected : Bool) : Plane ≃ₜ Plane :=
  (S₀.chart.symm.trans ((Homeomorph.refl ℝ).prodCongr
    (Homeomorph.mulLeft₀ (comparisonScale S₀ S₁ reflected)
      (comparisonScale_ne_zero S₀ S₁ reflected)))).trans S₁.chart

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
