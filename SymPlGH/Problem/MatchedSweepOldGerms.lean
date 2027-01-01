module

public import SymPlGH.Problem.CommonArcContactDrawing
public import PlanarHom.PlanarityLRRealizationGermPieces
public import SymPlGH.Problem.RimVertexHalfDisks

/-!
# Transport the old-arc germs at their literal interval addresses

A monotone reparametrization of the whole old arc respects the
direction of each incident consecutive piece. At a matched
endpoint, a sufficiently short part of either oriented piece
fits inside the actual target radial arm.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Kasteleyn RibbonDrawing PlaneDrawing

/-- An open interval neighbourhood of zero contains a closed
positive initial interval. -/
theorem exists_smallIntervalPrefix {U : Set I} (openU : IsOpen U) (zero : (0 : I) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t : I, (t : ℝ) ≤ ε → t ∈ U := by
  obtain ⟨r,positive,near⟩ := Metric.isOpen_iff.mp openU 0 zero
  let ε := min (r/2) 1
  refine ⟨ε,lt_min (half_pos positive) zero_lt_one,min_le_right _ _,?_⟩
  intro t early
  apply near
  change dist (t : ℝ) 0 < r
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (nonneg t)]
  exact (early.trans (min_le_left _ _)).trans_lt (half_lt_self positive)

namespace ArcContactPlacement

variable {V E A : Type} {G : MultiGraph V E} {row : ArcContactAddresses V E A}
  {D₀ D₁ : PlaneDrawing G} (P : ArcContactPlacement row D₀) (Q : ArcContactPlacement row D₁)

end ArcContactPlacement

end PlanarHom.MultiGraph
