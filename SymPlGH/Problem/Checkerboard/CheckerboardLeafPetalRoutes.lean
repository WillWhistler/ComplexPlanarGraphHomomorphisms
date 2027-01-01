module

public import SymPlGH.Problem.PrimalContourCaps
public import SymPlGH.Source.Checkerboard.CheckerboardLeafSplice

/-!
# The exact two primal contours of a selected leaf

The two retained edge names have different chart midpoints. At
the tip and at the base the leaf predicate gives the next dart
of the current vertex row. Those two exact turns follow their
own original live trees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (M : (current.componentPermutationSystem valid).LeafCut)

abbrev CheckerboardCheckerboardLeafPetalRoutes.p := source.rotationPermutation well
open CheckerboardCheckerboardLeafPetalRoutes
abbrev CheckerboardCheckerboardLeafPetalRoutes.q := current.rotationPermutation valid
abbrev CheckerboardCheckerboardLeafPetalRoutes.vertexClass (d : Fin current.dartCount) : OrbitQuotient (@q current valid) := ⟦d⟧
abbrev CheckerboardCheckerboardLeafPetalRoutes.routeType (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) (history : List NumericCheckerboardEdit)
    (a b : Fin current.dartCount) :=
  CheckerboardContourRoute well (@p source well)
    (checkerboardLiveVertexEdges (well := well) origin history (vertexClass (valid := valid) a))
    (checkerboardLiveVertexPorts well valid origin history (vertexClass (valid := valid) a))
    (origin a) (origin b)

/-- The two original primal routes at the physical endpoints of
a selected two-edge petal. Each uses the current successor's
literal original occurrence at both ends. -/
structure CheckerboardLeafPetalRoutes (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) (history : List NumericCheckerboardEdit)
    (M : (current.componentPermutationSystem valid).LeafCut) where
  tip : routeType well valid origin history M.nextDart M.dart
  base : routeType well valid origin history M.firstMate M.secondMate

namespace CheckerboardLeafPetalRoutes

variable {M} (routes : CheckerboardLeafPetalRoutes well valid origin state.2 M)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ d, origin (current.pairing d) = source.pairing (origin d))

abbrev CheckerboardCheckerboardLeafPetalRoutes.name (d : Fin current.dartCount) : source.CanonicalEdgeDart := source.checkerboardEdgeName well (origin d)
abbrev CheckerboardCheckerboardLeafPetalRoutes.point (d : Fin current.dartCount) := source.checkerboardMidpoint well (origin d)
open CheckerboardCheckerboardLeafPetalRoutes

include read mate in
/-- The two displayed edges keep their distinct original names. -/
theorem edgeNames_distinct :
    name (well := well) (origin := origin) M.nextDart ≠ name (well := well) (origin := origin) M.dart := by
  intro same
  rcases (source.checkerboardEdgeName_eq_iff_samePhysicalEdge well (origin M.nextDart) (origin M.dart)).mp same with
    once | other
  · exact M.dart_ne_next (read.contours.injective once).symm
  · have paired : origin M.firstMate = source.pairing (origin M.dart) := mate M.dart
    rw [← paired] at other
    exact M.firstMate_ne_next (read.contours.injective other).symm

include mate in
/-- The first mate has the same name as the dart. -/
theorem firstMate_name :
    name (well := well) (origin := origin) M.firstMate = name (well := well) (origin := origin) M.dart := by
  change source.checkerboardEdgeName well (origin (current.pairing M.dart)) = _
  rw [mate, source.checkerboardEdgeName_mate]

include mate in
/-- The second mate has the name of the next dart. -/
theorem secondMate_name :
    name (well := well) (origin := origin) M.secondMate = name (well := well) (origin := origin) M.nextDart := by
  change source.checkerboardEdgeName well (origin (current.pairing M.nextDart)) = _
  rw [mate, source.checkerboardEdgeName_mate]

include read in
theorem tip_forest :
    NamedEdgeForest (source.checkerboardEdgeSource (@p source well)) (source.checkerboardEdgeTarget (@p source well))
      (checkerboardLiveVertexEdges (well := well) origin state.2 (vertexClass (valid := valid) M.nextDart)) :=
  read.primal.forest.mono (namedSteinerEdges_subset _ _ _ _)

include read in
theorem base_forest :
    NamedEdgeForest (source.checkerboardEdgeSource (@p source well)) (source.checkerboardEdgeTarget (@p source well))
      (checkerboardLiveVertexEdges (well := well) origin state.2 (vertexClass (valid := valid) M.firstMate)) :=
  read.primal.forest.mono (namedSteinerEdges_subset _ _ _ _)

/-- The route through the tip runs from the second original
chart midpoint to the first, using both actual active arms. -/
def tipPath : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.tip.count+2) :=
  routes.tip.primalCappedPath (tip_forest (M := M) read) (edgeNames_distinct (M := M) read mate)
    (fun used => read.contours.fresh M.nextDart (Or.inl used.1))
    (fun used => read.contours.fresh M.dart (Or.inl used.1))

include mate in
/-- The route through the base runs back between those same
original chart midpoints. -/
def basePath : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.base.count+2) :=
  routes.base.primalCappedPath (base_forest (M := M) read) (by
    change name (well := well) (origin := origin) M.firstMate ≠ name (well := well) (origin := origin) M.secondMate
    rw [firstMate_name (M := M) mate,secondMate_name (M := M) mate]
    exact (edgeNames_distinct (M := M) read mate).symm)
    (fun used => read.contours.fresh M.firstMate (Or.inl used.1))
    (fun used => read.contours.fresh M.secondMate (Or.inl used.1))

/-- The tip path starts at the point of the next dart. -/
theorem tipPath_start :
    (routes.tipPath read mate).vertex 0 = point (well := well) (origin := origin) M.nextDart := rfl

/-- The tip path ends at the point of the dart. -/
theorem tipPath_finish :
    (routes.tipPath read mate).vertex (Fin.last (2*routes.tip.count+2)) = point (well := well) (origin := origin) M.dart :=
  CheckerboardContourRoute.primalCappedPath_finish _ _ _ _ _

/-- The base path starts at the point of the dart. -/
theorem basePath_start :
    (routes.basePath read mate).vertex 0 = point (well := well) (origin := origin) M.dart := by
  change source.checkerboardMidpoint well (origin (current.pairing M.dart)) = _
  rw [mate, source.checkerboardMidpoint_mate]

/-- The base path ends at the point of the next dart. -/
theorem basePath_finish :
    (routes.basePath read mate).vertex (Fin.last (2*routes.base.count+2)) = point (well := well) (origin := origin) M.nextDart := by
  rw [basePath,CheckerboardContourRoute.primalCappedPath_finish]
  change source.checkerboardMidpoint well (origin (current.pairing M.nextDart)) = _
  rw [mate,source.checkerboardMidpoint_mate]

abbrev liveTree (flag : Fin current.dartCount) :=
  checkerboardLiveVertexTree (well := well) origin state.2 (vertexClass (valid := valid) flag)

/-- Every uncapped occurrence of a live vertex contour lies in
the original Steiner tree belonging to that current vertex. -/
theorem rawPath_vertex_mem {start finish : Fin current.dartCount}
    (route : routeType well valid origin state.2 start finish)
    (forest : NamedEdgeForest (source.checkerboardEdgeSource (@p source well))
      (source.checkerboardEdgeTarget (@p source well))
      (checkerboardLiveVertexEdges (well := well) origin state.2 (vertexClass (valid := valid) start)))
    (j : Fin (2*route.count+1)) :
    (route.primalTrackPath forest).vertex j ∈ (liveTree (well := well) (valid := valid) (origin := origin) (state := state) start).vertices := by
  apply (route.primalTrackPath forest).vertices_in_subgraph _ ?_ ?_ j
  · rw [route.primalTrackPath_start forest]
    exact Or.inl ⟨_,⟨start,rfl,rfl⟩,rfl⟩
  · intro i
    obtain ⟨a,named,used⟩ := route.primalTrackPath_used forest i
    rwa [named]

/-- Every point of the cropped tip path is on its own live tree
or is the second active midpoint where that path starts. -/
theorem tipPath_beforeLast (i : Fin (2*routes.tip.count+2)) :
    (routes.tipPath read mate).vertex i.castSucc = source.checkerboardMidpoint well (origin M.nextDart) ∨
    (routes.tipPath read mate).vertex i.castSucc ∈
      (liveTree (well := well) (valid := valid) (origin := origin) (state := state) M.nextDart).vertices := by
  have reads : (routes.tipPath read mate).vertex i.castSucc = source.checkerboardMidpoint well (origin M.nextDart) ∨
      ∃ j : Fin (2*routes.tip.count+1),
        (routes.tipPath read mate).vertex i.castSucc = (routes.tip.primalTrackPath (tip_forest (M := M) read)).vertex j :=
    CheckerboardContourRoute.primalCappedPath_beforeLast _ _ _ _ _ i
  exact reads.imp id (fun ⟨j,address⟩ => address.symm ▸ rawPath_vertex_mem routes.tip (tip_forest (M := M) read) j)

/-- The cropped base path reads its own live tree or the first
active midpoint. -/
theorem basePath_beforeLast (i : Fin (2*routes.base.count+2)) :
    (routes.basePath read mate).vertex i.castSucc = source.checkerboardMidpoint well (origin M.dart) ∨
    (routes.basePath read mate).vertex i.castSucc ∈
      (liveTree (well := well) (valid := valid) (origin := origin) (state := state) M.firstMate).vertices := by
  have reads : (routes.basePath read mate).vertex i.castSucc = source.checkerboardMidpoint well (origin M.firstMate) ∨
      ∃ j : Fin (2*routes.base.count+1),
        (routes.basePath read mate).vertex i.castSucc = (routes.base.primalTrackPath (base_forest (M := M) read)).vertex j :=
    CheckerboardContourRoute.primalCappedPath_beforeLast _ _ _ _ _ i
  exact reads.imp (fun h => h.trans (routes.basePath_start read mate))
    (fun ⟨j,address⟩ => address.symm ▸ rawPath_vertex_mem routes.base (base_forest (M := M) read) j)

end CheckerboardLeafPetalRoutes

end SymPlGH.Source.MapCode
