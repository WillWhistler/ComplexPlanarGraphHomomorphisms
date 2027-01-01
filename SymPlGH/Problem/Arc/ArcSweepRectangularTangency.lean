module

public import SymPlGH.Problem.RoundDiskChord
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A tangency in a marked local chart

The old local cut starts on the bottom of the chart. Its two
ends stay fixed as the middle passes the one physical edge.
At the first meeting the cut is tangent. Afterwards the two
transverse meetings have opposite directions along the edge.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set unitInterval

/-- The closed local window in the chart coordinates. -/
def window : Set Plane := {z | (-1 : ℝ) ≤ z.1 ∧ z.1 ≤ 1 ∧ (-1 : ℝ) ≤ z.2 ∧ z.2 ≤ 1}

/-- The one physical edge segment in the local window. -/
def axis : Set Plane := {z | (-1 : ℝ) ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = 0}

/-- The signed height of the moving cut over the physical edge. -/
def height (s : I) (x : ℝ) : ℝ := 2*(s : ℝ)*(1-x^2)-1

def ArcSweepRectangularTangency.position (s t : I) : Plane := (2*(t : ℝ)-1,height s (2*(t : ℝ)-1))
open ArcSweepRectangularTangency

theorem position_continuous : Continuous (fun st : I × I => position st.1 st.2) := by
  unfold position height
  fun_prop

/-- One actual local path at each time, with both old sites fixed. -/
def path (H : Plane ≃ₜ Plane) (s : I) : Path (H (-1,-1)) (H (1,-1)) where
  toFun t := H (position s t)
  continuous_toFun := H.continuous.comp (position_continuous.comp (continuous_const.prodMk continuous_id))
  source' := by norm_num [position,height]
  target' := by norm_num [position,height]

/-- The sweep path is simple. -/
theorem path_simple (H : Plane ≃ₜ Plane) (s : I) : Function.Injective (path H s) := by
  intro a b same
  have x := congrArg Prod.fst (H.injective same)
  apply Subtype.ext
  change 2*(a : ℝ)-1 = 2*(b : ℝ)-1 at x
  linarith

/-- The positive horizontal coordinate at the second of the two
new intersections, along the original left-to-right edge. -/
def contact (s : I) : ℝ := Real.sqrt (1 - (2*(s : ℝ))⁻¹)

end PlanarHom.MultiGraph.ArcSweepFinger
