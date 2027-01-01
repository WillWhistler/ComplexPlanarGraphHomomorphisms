module

public import SymPlGH.Problem.Checkerboard.CheckerboardContourTrackPaths
public import SymPlGH.Problem.Checkerboard.CheckerboardOriginalCornerCycle
public import SymPlGH.Problem.OccurrencePathEnds
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents

/-!
# Exact directed paths around a live black corner

The primal path follows its retained vertex successor from the
previous edge to the named edge. The dual path follows the
inverse face order back to the previous edge. Both use the same
original chart midpoints and literal original tracks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

abbrev CheckerboardCheckerboardLiveCornerRoutes.q := current.rotationPermutation valid
open CheckerboardCheckerboardLiveCornerRoutes
abbrev CheckerboardCheckerboardLiveCornerRoutes.p := source.rotationPermutation well
abbrev CheckerboardCheckerboardLiveCornerRoutes.f := @q current valid * current.pairingPermutation valid
abbrev CheckerboardCheckerboardLiveCornerRoutes.g := @p source well * source.pairingPermutation well
abbrev CheckerboardCheckerboardLiveCornerRoutes.previous (d : Fin current.dartCount) := (@f current valid).symm d
abbrev primalStart (d : Fin current.dartCount) := current.pairing (previous (valid := valid) d)
abbrev CheckerboardCheckerboardLiveCornerRoutes.v (d : Fin current.dartCount) : OrbitQuotient (@q current valid) := ⟦primalStart (valid := valid) d⟧
abbrev CheckerboardCheckerboardLiveCornerRoutes.host (d : Fin current.dartCount) : OrbitQuotient (@f current valid) := ⟦d⟧

/-- Both simple tree routes around one named side of a live
checkerboard edge, with the original flags at their ends. -/
structure CheckerboardLiveCornerRoutes (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (history : List NumericCheckerboardEdit) (d : Fin current.dartCount) where
  primal : CheckerboardContourRoute well (@p source well)
    (checkerboardLiveVertexEdges (well := well) origin history (v (valid := valid) d))
    (checkerboardLiveVertexPorts well valid origin history (v (valid := valid) d))
    (origin (primalStart (valid := valid) d)) (origin d)
  dual : CheckerboardContourRoute well (@g source well).symm
    (checkerboardLiveFaceEdges (well := well) origin colour history (host (valid := valid) d))
    (checkerboardLiveFacePorts well valid origin colour history (host (valid := valid) d))
    (origin d) (origin (previous (valid := valid) d))

namespace CheckerboardLiveCornerRoutes

variable {colour} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)

abbrev CheckerboardCheckerboardLiveCornerRoutes.S (flag : Fin current.dartCount) := checkerboardLiveVertexTree (well := well) origin state.2 (v (valid := valid) flag)
abbrev CheckerboardCheckerboardLiveCornerRoutes.T (shade : (current.componentPermutationSystem valid).CheckerboardColouring) (flag : Fin current.dartCount) :=
  checkerboardLiveFaceTree (well := well) origin shade state.2 (host (valid := valid) flag)
open CheckerboardCheckerboardLiveCornerRoutes
abbrev belowMid (flag : Fin current.dartCount) := source.checkerboardMidpoint well (origin (previous (valid := valid) flag))
abbrev aboveMid (flag : Fin current.dartCount) := source.checkerboardMidpoint well (origin flag)

theorem primal_forest (read : source.CheckerboardForestRead well state current valid origin)
    (d : Fin current.dartCount) :
    NamedEdgeForest (source.checkerboardEdgeSource (@p source well)) (source.checkerboardEdgeTarget (@p source well))
      (checkerboardLiveVertexEdges (well := well) origin state.2 (v (valid := valid) d)) :=
  read.primal.forest.mono (namedSteinerEdges_subset _ _ _ _)

theorem dual_forest (read : source.CheckerboardForestRead well state current valid origin)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring) (d : Fin current.dartCount) :
    NamedEdgeForest (source.checkerboardEdgeSource (@g source well)) (source.checkerboardEdgeTarget (@g source well))
      (checkerboardLiveFaceEdges (well := well) origin colour state.2 (host (valid := valid) d)) :=
  read.dual.forest.mono (namedSteinerEdges_subset _ _ _ _)

/-- The primal portion follows the retained vertex tree from
the previous chart to the named chart. -/
def primalPath (read : source.CheckerboardForestRead well state current valid origin) :
    NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.primal.count) :=
  routes.primal.primalTrackPath (primal_forest read d)

/-- The dual portion follows the retained host tree in the
opposite direction between those charts. -/
def dualPath (read : source.CheckerboardForestRead well state current valid origin) :
    NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.dual.count) :=
  routes.dual.dualTrackPath (dual_forest read colour d)

/-- Every step of the primal path is an edge of the primal live tree of the corner. -/
theorem primalPath_step_mem (read : source.CheckerboardForestRead well state current valid origin)
    (i : Fin (2*routes.primal.count)) :
    ((routes.primalPath read).step i).1 ∈ (S (well := well) (valid := valid) (origin := origin) (state := state) d).edges := by
  obtain ⟨a,address,used⟩ := routes.primal.primalTrackPath_used (primal_forest read d) i
  change ((routes.primal.primalTrackPath (primal_forest read d)).step i).1 ∈ _
  rwa [address]

/-- Every step of the dual path is an edge of the dual live tree of the corner. -/
theorem dualPath_step_mem (read : source.CheckerboardForestRead well state current valid origin)
    (i : Fin (2*routes.dual.count)) :
    ((routes.dualPath read).step i).1 ∈ (T (well := well) (origin := origin) (state := state) colour d).edges := by
  obtain ⟨a,address,used⟩ := routes.dual.dualTrackPath_used (dual_forest read colour d) i
  change ((routes.dual.dualTrackPath (dual_forest read colour d)).step i).1 ∈ _
  rwa [address]

/-- Every vertex of the primal path is a vertex of the primal live tree of the corner. -/
theorem primalPath_vertex_mem (read : source.CheckerboardForestRead well state current valid origin)
    (i : Fin (2*routes.primal.count+1)) :
    (routes.primalPath read).vertex i ∈ (S (well := well) (valid := valid) (origin := origin) (state := state) d).vertices := by
  apply (routes.primalPath read).vertices_in_subgraph _ ?_ (routes.primalPath_step_mem read) i
  change (routes.primal.primalTrackPath (primal_forest read d)).vertex 0 ∈ _
  rw [CheckerboardContourRoute.primalTrackPath_start]
  exact Or.inl ⟨_,⟨primalStart (valid := valid) d,rfl,rfl⟩,rfl⟩

/-- At a black corner, every vertex of the dual path is a vertex of the dual live tree of the
    corner. -/
theorem dualPath_vertex_mem (read : source.CheckerboardForestRead well state current valid origin)
    (black : colour.faceColour d = true) (i : Fin (2*routes.dual.count+1)) :
    (routes.dualPath read).vertex i ∈ (T (well := well) (origin := origin) (state := state) colour d).vertices := by
  apply (routes.dualPath read).vertices_in_subgraph _ ?_ (routes.dualPath_step_mem read) i
  change (routes.dual.dualTrackPath (dual_forest read colour d)).vertex 0 ∈ _
  rw [CheckerboardContourRoute.dualTrackPath_start]
  exact Or.inl ⟨_,⟨d,black,rfl,rfl⟩,rfl⟩

/-- No retained chart midpoint lies in a live primal or dual tree. -/
theorem retainedMidpoint_off_trees (read : source.CheckerboardForestRead well state current valid origin)
    (d flag : Fin current.dartCount) :
    source.checkerboardMidpoint well (origin flag) ∉ (S (well := well) (valid := valid) (origin := origin) (state := state) d).vertices ∧
    source.checkerboardMidpoint well (origin flag) ∉ (T (well := well) (origin := origin) (state := state) colour d).vertices := by
  exact ⟨fun hit => read.contours.fresh flag (Or.inl (checkerboardPrimalSteinerTree_point_shape _ _ (source.checkerboardMidpoint well (origin flag)) hit)),
    fun hit => read.contours.fresh flag (Or.inr (checkerboardDualSteinerTree_point_shape _ _ (source.checkerboardMidpoint well (origin flag)) hit))⟩

/-- The named chart and the previous chart are different original
midpoints. Their original mate is read through the same crosswalk. -/
theorem cornerMidpoints_distinct (read : source.CheckerboardForestRead well state current valid origin)
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a)) (d : Fin current.dartCount) :
    belowMid (well := well) (valid := valid) (origin := origin) d ≠ aboveMid (well := well) (origin := origin) d := by
  intro equal
  have named := Sum.inl.inj (Sum.inr.inj equal)
  rcases (source.checkerboardEdgeName_eq_iff_samePhysicalEdge well (origin (previous (valid := valid) d)) (origin d)).mp
    named with same | opposite
  · exact (checkerboardPredecessor_separation colour d).1 (read.contours.injective same)
  · rw [← mate d] at opposite
    exact (checkerboardPredecessor_separation colour d).2 (read.contours.injective opposite)

end CheckerboardLiveCornerRoutes

end SymPlGH.Source.MapCode
