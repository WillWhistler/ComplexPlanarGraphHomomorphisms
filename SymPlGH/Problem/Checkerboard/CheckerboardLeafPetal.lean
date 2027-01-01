module

public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents

/-!
# Draw the leaf petal with its original retained tracks

The two live vertex trees supply the two sides of the petal.
Its four named primal half-edges are actual curves of the fixed
original drawing, including both of their common chart midpoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev q := current.rotationPermutation valid
private abbrev p := source.rotationPermutation well
abbrev CheckerboardLeafPetal.G := source.checkerboardTrackGraph well
open CheckerboardLeafPetal

variable (read : source.CheckerboardForestRead well state current valid origin)
variable (D : PlaneDrawing (G (well := well)))
variable (originInjective : Function.Injective origin)
variable (mate : ∀ d, origin (current.pairing d) = source.pairing (origin d))
variable (apart : Disjoint (checkerboardActiveOriginalEdges well origin)
  (source.checkerboardPrimalEdges state.2 ∪ source.checkerboardDualEdges state.2))

end SymPlGH.Source.MapCode
