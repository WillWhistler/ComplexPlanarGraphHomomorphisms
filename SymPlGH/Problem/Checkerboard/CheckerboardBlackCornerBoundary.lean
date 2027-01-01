module

public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents

/-!
# A black corner on actual retained tracks

The live vertex and host trees supply two disjoint paths. The
four attached original spokes give their common chart midpoints.
The corner reads the incoming and outgoing flags of the stored face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (D : PlaneDrawing (source.checkerboardTrackGraph well))
variable (originInjective : Function.Injective origin)
variable (mate : ∀ d, origin (current.pairing d) = source.pairing (origin d))
variable (forestApart : Disjoint (source.checkerboardPrimalEdges state.2) (source.checkerboardDualEdges state.2))
variable (liveApart : Disjoint (checkerboardActiveOriginalEdges well origin)
  (source.checkerboardPrimalEdges state.2 ∪ source.checkerboardDualEdges state.2))

private abbrev face := current.rotationPermutation valid * current.pairingPermutation valid

end SymPlGH.Source.MapCode
