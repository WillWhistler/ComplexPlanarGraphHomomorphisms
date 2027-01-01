module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveContour
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents

/-!
# Kept ports at an original site of a live tree

Every retained arm incident with a live tree is either one of
that tree's own tracks or a chart spoke belonging to that same
current orbit. These are precisely the marks of its contour scan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

abbrev CheckerboardLiveContourPorts.q := current.rotationPermutation valid
open CheckerboardLiveContourPorts
abbrev CheckerboardLiveContourPorts.face := @q current valid * current.pairingPermutation valid
private abbrev live := checkerboardLiveTrackGraph (well := well) origin colour state.2

/-- The original half-edge flags of one live vertex that take
part in its retained row. -/
def checkerboardLiveVertexPorts (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) (history : List NumericCheckerboardEdit)
    (v : OrbitQuotient (@q current valid)) : Set (Fin source.dartCount) :=
  {a | source.checkerboardEdgeName well a ∈ checkerboardLiveVertexEdges (well := well) origin history v} ∪
    Set.range (origin ∘ (Subtype.val : {d // (⟦d⟧ : OrbitQuotient (@q current valid)) = v} → Fin current.dartCount))

/-- The original face-side flags of one live black host that take
part in its retained row. -/
def checkerboardLiveFacePorts (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (history : List NumericCheckerboardEdit) (f : OrbitQuotient (@face current valid)) :
    Set (Fin source.dartCount) :=
  {a | source.checkerboardEdgeName well a ∈ checkerboardLiveFaceEdges (well := well) origin colour history f} ∪
    Set.range (origin ∘ (Subtype.val : {d // (⟦d⟧ : OrbitQuotient (@face current valid)) = f} → Fin current.dartCount))

end SymPlGH.Source.MapCode
