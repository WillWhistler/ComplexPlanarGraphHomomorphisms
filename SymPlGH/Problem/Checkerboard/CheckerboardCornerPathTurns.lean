module

public import SymPlGH.Problem.Checkerboard.CheckerboardCornerCappedPaths

/-!
# The two literal darts at each capped-path turn

An original tree site occurs at an odd position of its capped
path. A crossed forest midpoint occurs at a positive even
position. At both kinds of sites the two adjacent darts have
their original stored flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn

variable {V E : Type} {G : MultiGraph V E}

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (black : colour.faceColour d = true)

private abbrev previous (d : Fin current.dartCount) :=
  (current.rotationPermutation valid * current.pairingPermutation valid).symm d
private abbrev previousMate (d : Fin current.dartCount) := current.pairing (previous (valid := valid) d)

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
