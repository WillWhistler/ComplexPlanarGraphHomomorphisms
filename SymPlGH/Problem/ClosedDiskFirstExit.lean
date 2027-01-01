module

public import SymPlGH.Problem.ClosedDiskRouteCut
public import PlanarHom.FisherTrianglePermutation

/-!
# Cut an original arc at its first exit

Use the last-entry theorem on the reversed parameter. The prefix up
to this cut stays in the open disc, and the cut is an actual
point of the original arc on the disc boundary.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- An arc from the interior to the exterior has a first boundary
contact with an entirely interior initial portion. -/
theorem exists_closedDisk_firstExit (H : Plane ≃ₜ Plane) (r : ℝ) (arc : C(I,Plane))
    (startsInside : arc 0 ∈ H '' Metric.ball (0 : Plane) r)
    (endsOutside : arc 1 ∉ H '' Metric.closedBall (0 : Plane) r) :
    ∃ cut : I, Inside cut ∧ arc cut ∈ H '' Metric.sphere (0 : Plane) r ∧
      ∀ t : I, t < cut → arc t ∈ H '' Metric.ball (0 : Plane) r := by
  let rev := PlaneDrawing.reverseTime
  have first : rev 0 = 1 := by
    apply Subtype.ext
    change (1:ℝ)-0 = 1
    ring
  have last : rev 1 = 0 := by
    apply Subtype.ext
    change (1:ℝ)-1 = 0
    ring
  have twice (t : I) : rev (rev t) = t := by
    apply Subtype.ext
    change 1-(1-(t:ℝ)) = (t:ℝ)
    ring
  have backwardsStart : arc (rev 0) ∉ H '' Metric.closedBall (0 : Plane) r := by rwa [first]
  have backwardsFinish : arc (rev 1) ∈ H '' Metric.ball (0 : Plane) r := by rwa [last]
  obtain ⟨cut,inside,boundary,after⟩ :=
    exists_closedDisk_finalEntry H r (arc.comp rev) backwardsStart backwardsFinish
  refine ⟨rev cut,PlaneDrawing.orientedTime_inside true cut inside,boundary,?_⟩
  intro t before
  have reversed : cut < rev t := by
    change (cut:ℝ) < 1-(t:ℝ)
    change (t:ℝ) < 1-(cut:ℝ) at before
    linarith
  have read : arc (rev (rev t)) ∈ H '' Metric.ball (0 : Plane) r := after (rev t) reversed
  rwa [twice] at read

end PlanarHom.MultiGraph
