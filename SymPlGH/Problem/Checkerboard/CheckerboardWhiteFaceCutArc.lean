module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteFaceRoute
public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackConnected

/-!
# A literal crosscut through an old white face

Follow the original white-side spoke from each displayed chart
midpoint to its original face centre. Join the centres using the
old dual tree. The resulting embedded arc meets the old live
carrier exactly at the two indicated original chart sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom.MultiGraph Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (D : PlaneDrawing (source.checkerboardTrackGraph well))

abbrev CheckerboardWhiteFaceCutArc.f := source.rotationPermutation well * source.pairingPermutation well
open CheckerboardWhiteFaceCutArc
private abbrev live := checkerboardLiveTrackGraph (well := well) origin colour state.2

/-- The precise original tracks that may be used by the crosscut. -/
def checkerboardWhiteFaceCutGraph (well : source.WellFormed) (history : List NumericCheckerboardEdit)
    (a b : Fin source.dartCount) : SelectedSubgraph (source.checkerboardTrackGraph well) :=
  (checkerboardDualSteinerTree well (source.checkerboardDualEdges history)
    ({⟦a⟧,⟦b⟧} : Set (OrbitQuotient (f (well := well))))).union
    (checkerboardTrackSubgraph well ({Sum.inr a,Sum.inr b} : Set source.CheckerboardTrack) ∅)

end SymPlGH.Source.MapCode
