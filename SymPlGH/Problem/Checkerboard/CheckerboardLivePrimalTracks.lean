module

public import SymPlGH.Source.Checkerboard.CheckerboardTrackGraph
public import PlanarHom.PlaneDrawingEdgeKeys
public import PlanarHom.PlaneDrawingUnsubdivide
public import PlanarHom.PlanarExternalArcFaces
public import SymPlGH.Problem.Checkerboard.CheckerboardRetainedReembedding
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents

/-!
# The primal part of the live original carrier

The retained chart half-edges and the live vertex trees use only
original primal tracks. Every original face centre lies off this
carrier. The midpoint of a deleted original edge lies off it too.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable (origin : Fin current.dartCount → Fin source.dartCount) (history : List NumericCheckerboardEdit)

abbrev CheckerboardLivePrimalTracks.q := current.rotationPermutation valid
open CheckerboardLivePrimalTracks
abbrev CheckerboardLivePrimalTracks.G := source.checkerboardTrackGraph well

/-- The literal primal tracks of the live diagram before adding
its black-face host spokes and host trees. -/
def checkerboardLivePrimalTrackGraph : SelectedSubgraph (G (well := well)) :=
  checkerboardTrackSubgraph well
    (Set.range (fun d => Sum.inl (origin d)) ∪
      {a | ∃ v : OrbitQuotient (q (valid := valid)),
        a ∈ (checkerboardLiveVertexTree (well := well) origin history v).edges})
    {x | ∃ v : OrbitQuotient (q (valid := valid)),
      x ∈ (checkerboardLiveVertexTree (well := well) origin history v).vertices}

end SymPlGH.Source.MapCode
