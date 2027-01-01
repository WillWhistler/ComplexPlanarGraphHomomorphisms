module

public import SymPlGH.Problem.AccessibleArcAmbientChart

/-!
# Straighten an arc with two free endpoint balls

The straight segments into the free balls give polygonal access.
The ambient chart preserves the actual parametrized arc as a set
and sends the two model endpoints to the two specified old ports.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

private abbrev coordinates := euclideanCoordinates.toHomeomorph

end PlanarHom.MultiGraph
