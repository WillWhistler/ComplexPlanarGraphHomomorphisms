module

public import SymPlGH.Problem.RelativeEvacuationPayload

/-!
# Shared legs from a contracted disk to the original ports

In disk coordinates contract about any interior point. Each
outer port and its contracted copy are joined by their radial
segment. The legs are disjoint and meet the two boundaries only
at the named contacts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval

private def radial (c : Plane) (r : ℝ) (p : Plane) : Plane := c+r • (p-c)

end PlanarHom.MultiGraph
