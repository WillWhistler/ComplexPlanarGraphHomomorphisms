module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation
public import SymPlGH.Source.OrbitCountRotation
public import SymPlGH.Source.Permutation.PermutationOrbitProductIdentity

/-!
# Quadrilateral walks of the original track graph

There is one face walk for each original corner dart. Its flags
run from the original vertex to the outgoing midpoint, then to
the face centre and the preceding midpoint, and back to the vertex.
Repeated original edges or vertices are allowed in the walk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.PlanarityLRRealization

variable {code : MapCode} (well : code.WellFormed)

private abbrev face := code.rotationPermutation well * code.pairingPermutation well
private abbrev vertex := checkerboardTrackVertexDart (code := code)
private abbrev primal := checkerboardTrackPrimalDart (code := code)
private abbrev dual := checkerboardTrackDualDart (code := code)
private abbrev centre := checkerboardTrackFaceDart (code := code)

/-- The face successor of the track graph: its rotation after dart reversal. -/
abbrev checkerboardTrackFaceTurn : Perm code.CheckerboardTrackDart :=
  (checkerboardTrackRows well).rotation * reversePerm code.CheckerboardTrack

end SymPlGH.Source.MapCode
