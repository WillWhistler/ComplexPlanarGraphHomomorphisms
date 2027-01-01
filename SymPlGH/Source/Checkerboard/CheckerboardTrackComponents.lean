module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation
public import SymPlGH.Source.GeneratedComponentTrace
public import SymPlGH.Source.Permutation.PermutationEulerBound

/-!
# Connected components of the original track graph

Following a half-edge through its midpoint reaches the mate's
original vertex. Every track dart attaches to its original dart,
so the added midpoints and centres do not change components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom.PlanarityLRRealization

variable {code : MapCode} (well : code.WellFormed)

private abbrev oldSystem := code.componentPermutationSystem well
private abbrev originalFace := code.rotationPermutation well * code.pairingPermutation well
private abbrev vertex := checkerboardTrackVertexDart (code := code)
private abbrev primal := checkerboardTrackPrimalDart (code := code)
private abbrev dual := checkerboardTrackDualDart (code := code)
private abbrev centre := checkerboardTrackFaceDart (code := code)

private def originalDart : code.CheckerboardTrackDart → Fin code.dartCount
  | (.inl d,_) | (.inr d,_) => d

end SymPlGH.Source.MapCode
