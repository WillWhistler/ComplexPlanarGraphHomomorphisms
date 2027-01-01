module

public import SymPlGH.Source.Checkerboard.CheckerboardSteinerContourRoute
public import SymPlGH.Problem.Checkerboard.CheckerboardCornerCappedPaths
public import SymPlGH.Problem.Numbered.NumberedForestCommonPrefix

/-!
# The original host contour and its named forest occurrences

Every named crossing contributes both original face-side
tracks to the literal capped host path.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (black : colour.faceColour d = true)

private abbrev originalFace := source.rotationPermutation well * source.pairingPermutation well
private abbrev face := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (face (valid := valid)).symm d

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
