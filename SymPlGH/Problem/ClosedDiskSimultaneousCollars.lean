module

public import SymPlGH.Problem.ClosedDiskComplement
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Enlarge disjoint closed discs simultaneously

When a disc receives its outer collar, avoid every other current
closed disc and the fixed closed exterior set. All chosen enlarged
discs therefore stay disjoint and leave a path-connected exterior.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Classical Set

variable {J : Type} [Finite J] (H : J → Plane ≃ₜ Plane)

/-- The image of the closed ball of radius `r i` under the `i`-th homeomorphism. -/
def homeomorphicClosedDiskAtRadius (r : J → ℝ) (i : J) : Set Plane :=
  H i '' Metric.closedBall (0 : Plane) (r i)

end PlanarHom.MultiGraph
