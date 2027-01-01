module

public import SymPlGH.Problem.Checkerboard.CheckerboardLeafPetalRim
public import SymPlGH.Problem.Checkerboard.CheckerboardRimPortReads

/-!
# The two chart joins of an original leaf petal

Each join keeps precisely the two primal arms of its original
physical edge. The selected face dart distinguishes the two
omitted dual spokes at that chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLeafPetalRoutes

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {M : (current.componentPermutationSystem valid).LeafCut}
variable (routes : CheckerboardLeafPetalRoutes well valid origin state.2 M)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))

private abbrev c := routes.petalCycle read mate
private abbrev p := 2*routes.tip.count+2
private abbrev q := 2*routes.base.count+2
private abbrev arm := checkerboardTrackPrimalDart (code := source)

end SymPlGH.Source.MapCode.CheckerboardLeafPetalRoutes
