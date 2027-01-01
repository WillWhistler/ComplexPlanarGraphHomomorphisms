module

public import SymPlGH.Problem.Checkerboard.CheckerboardBigonPrimalRim
public import SymPlGH.Problem.Directed.DirectedCycleSelectedRim

/-!
# Original track types on the primal bigon rim
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev p := source.rotationPermutation well
abbrev CheckerboardBigonRimShapes.f := current.rotationPermutation valid * current.pairingPermutation valid
open CheckerboardBigonRimShapes

variable {d : Fin current.dartCount} (routes : CheckerboardBigonPrimalRoutes well valid origin state.2 d)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (different : source.checkerboardEdgeName well (origin d) ≠
  source.checkerboardEdgeName well (origin (current.faceRotation d)))
variable (two : TwoDartCycle (f (valid := valid)) d)

end SymPlGH.Source.MapCode
