module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackGraph

/-!
# Connectivity of the live track carrier

Two active half-edge ends in one current vertex are joined along
its own Steiner tree. The mate step crosses the chart midpoint,
and every black face tree attaches to at least one retained host
when it has any selected point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom PlanarHom.MultiGraph

/-- A path survives enlarging both of its selections. -/
theorem reachable_mono {V E : Type*} {G : MultiGraph V E} {S T : SelectedSubgraph G}
    (vertices : S.vertices ⊆ T.vertices) (edges : S.edges ⊆ T.edges)
    {a b : V} (path : S.Reachable a b) : T.Reachable a b := by
  induction path with
  | refl v inside => exact .refl v (vertices inside)
  | forward e use => exact .forward e (edges use)
  | backward e use => exact .backward e (edges use)
  | trans _ _ first second => exact .trans first second

/-- The same selected path can be traversed backwards. -/
theorem reachable_symm {V E : Type*} {G : MultiGraph V E} {S : SelectedSubgraph G}
    {a b : V} (path : S.Reachable a b) : S.Reachable b a := by
  induction path with
  | refl v inside => exact .refl v inside
  | forward e use => exact .backward e use
  | backward e use => exact .forward e use
  | trans _ _ first second => exact .trans second first

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

abbrev CheckerboardLiveTrackConnected.G := source.checkerboardTrackGraph well
open CheckerboardLiveTrackConnected
abbrev CheckerboardLiveTrackConnected.q := current.rotationPermutation valid
abbrev CheckerboardLiveTrackConnected.face := @q current valid * current.pairingPermutation valid
private abbrev live (colour : (current.componentPermutationSystem valid).CheckerboardColouring) :=
  checkerboardLiveTrackGraph (well := well) origin colour state.2
private abbrev vertexTree (v : OrbitQuotient (@q current valid)) :=
  checkerboardLiveVertexTree (well := well) origin state.2 v
abbrev faceTree (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (f : OrbitQuotient (@face current valid)) :=
  checkerboardLiveFaceTree (well := well) origin colour state.2 f


variable (read : source.CheckerboardForestRead well state current valid origin)

end SymPlGH.Source.MapCode
