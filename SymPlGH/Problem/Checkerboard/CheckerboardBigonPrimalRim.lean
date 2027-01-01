module

public import SymPlGH.Problem.Checkerboard.CheckerboardLivePrimalTracks
public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonHostPath
public import SymPlGH.Problem.Checkerboard.CheckerboardLeafPetalAngles
public import SymPlGH.Problem.Checkerboard.CheckerboardPrimalMidpointSectors
public import SymPlGH.Problem.OppositePathEdges

/-!
# The original primal rim of a displayed bigon

Each face successor specifies one exact vertex-tree turn.
Their paths connect the same chart midpoints in opposite
directions, with all interior sites in distinct old trees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn Set
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}

abbrev CheckerboardBigonPrimalRim.q := current.rotationPermutation valid
open CheckerboardBigonPrimalRim
abbrev CheckerboardBigonPrimalRim.f := q (valid := valid) * current.pairingPermutation valid
abbrev CheckerboardBigonPrimalRim.p := source.rotationPermutation well
abbrev CheckerboardBigonPrimalRim.v (a : Fin current.dartCount) : OrbitQuotient (@q current valid) := ⟦a⟧
abbrev firstStart (d : Fin current.dartCount) := current.pairing (current.faceRotation d)
abbrev secondStart (d : Fin current.dartCount) := current.pairing d
abbrev CheckerboardBigonPrimalRim.tree (a : Fin current.dartCount) :=
  checkerboardLiveVertexTree (well := well) origin state.2 (v (valid := valid) a)
abbrev CheckerboardBigonPrimalRim.name (x : Fin current.dartCount) := source.checkerboardEdgeName well (origin x)
abbrev CheckerboardBigonPrimalRim.point (x : Fin current.dartCount) := source.checkerboardMidpoint well (origin x)

abbrev CheckerboardBigonPrimalRim.routeType (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) (history : List NumericCheckerboardEdit)
    (a b : Fin current.dartCount) :=
  CheckerboardContourRoute well (@p source well)
    (checkerboardLiveVertexEdges (well := well) origin history (v (valid := valid) a))
    (checkerboardLiveVertexPorts well valid origin history (v (valid := valid) a)) (origin a) (origin b)

/-- The original two current-vertex contour turns of one displayed
two-dart face, indexed by the actual left rotation successors. -/
structure CheckerboardBigonPrimalRoutes (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) (history : List NumericCheckerboardEdit)
    (d : Fin current.dartCount) where
  first : routeType well valid origin history (firstStart d) d
  second : routeType well valid origin history (secondStart d) (current.faceRotation d)

variable (read : source.CheckerboardForestRead well state current valid origin)

namespace CheckerboardBigonPrimalRoutes

variable {d : Fin current.dartCount} (routes : CheckerboardBigonPrimalRoutes well valid origin state.2 d)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (different : name (well := well) (origin := origin) d ≠
  name (well := well) (origin := origin) (current.faceRotation d))

include mate in
private theorem name_mate (x : Fin current.dartCount) :
    name (well := well) (origin := origin) (current.pairing x) = name (well := well) (origin := origin) x := by
  unfold name
  rw [mate,source.checkerboardEdgeName_mate]

include mate in
theorem point_mate (x : Fin current.dartCount) :
    point (well := well) (origin := origin) (current.pairing x) = point (well := well) (origin := origin) x := by
  unfold point
  rw [mate,source.checkerboardMidpoint_mate]

include mate different in
/-- The first names are distinct. -/
theorem firstNames_distinct :
    name (well := well) (origin := origin) (firstStart d) ≠ name (well := well) (origin := origin) d := by
  rw [name_mate mate]
  exact different.symm

include mate different in
/-- The second names are distinct. -/
theorem secondNames_distinct :
    name (well := well) (origin := origin) (secondStart d) ≠ name (well := well) (origin := origin) (current.faceRotation d) := by
  rw [name_mate mate]
  exact different

include read in
theorem forest (x : Fin current.dartCount) :
    NamedEdgeForest (source.checkerboardEdgeSource (@p source well)) (source.checkerboardEdgeTarget (@p source well))
      (checkerboardLiveVertexEdges (well := well) origin state.2 (v (valid := valid) x)) :=
  read.primal.forest.mono (namedSteinerEdges_subset _ _ _ _)

include read in
abbrev CheckerboardBigonPrimalRim.capped {a b : Fin current.dartCount} (route : routeType well valid origin state.2 a b)
    (apart : name (well := well) (origin := origin) a ≠ name (well := well) (origin := origin) b) :=
  route.primalCappedPath (forest read a) apart
    (fun used => read.contours.fresh a (Or.inl used.1)) (fun used => read.contours.fresh b (Or.inl used.1))
open CheckerboardBigonPrimalRim

/-- The first rim arc runs between the original midpoints through
the current vertex carrying the second dart's mate. -/
def firstPath : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.first.count+2) :=
  capped read routes.first (firstNames_distinct mate different)

/-- The second rim arc returns through the opposite old vertex. -/
def secondPath : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.second.count+2) :=
  capped read routes.second (secondNames_distinct mate different)

/-- The first rim path starts at the first vertex point. -/
theorem firstPath_start :
    (routes.firstPath read mate different).vertex 0 = point (well := well) (origin := origin) (current.faceRotation d) :=
  point_mate mate _

/-- The first rim path ends at the second vertex point. -/
theorem firstPath_finish :
    (routes.firstPath read mate different).vertex (Fin.last _) = point (well := well) (origin := origin) d :=
  CheckerboardContourRoute.primalCappedPath_finish routes.first (forest read (firstStart d))
    (firstNames_distinct mate different) (fun used => read.contours.fresh (firstStart d) (Or.inl used.1))
    (fun used => read.contours.fresh d (Or.inl used.1))

/-- The second rim path starts at the vertex point of the dart. -/
theorem secondPath_start :
    (routes.secondPath read mate different).vertex 0 = point (well := well) (origin := origin) d :=
  point_mate mate _

/-- The second rim path ends at the vertex point of the face rotation of the dart. -/
theorem secondPath_finish :
    (routes.secondPath read mate different).vertex (Fin.last _) = point (well := well) (origin := origin) (current.faceRotation d) :=
  CheckerboardContourRoute.primalCappedPath_finish routes.second (forest read (secondStart d))
    (secondNames_distinct mate different) (fun used => read.contours.fresh (secondStart d) (Or.inl used.1))
    (fun used => read.contours.fresh (current.faceRotation d) (Or.inl used.1))

include read in
theorem cropped {a b : Fin current.dartCount} (route : routeType well valid origin state.2 a b)
    (apart : name (well := well) (origin := origin) a ≠ name (well := well) (origin := origin) b)
    (i : Fin (2*route.count+2)) :
    (capped read route apart).vertex i.castSucc = point (well := well) (origin := origin) a ∨
    (capped read route apart).vertex i.castSucc ∈
      (tree (well := well) (valid := valid) (origin := origin) (state := state) a).vertices := by
  have reads : (capped read route apart).vertex i.castSucc = point (well := well) (origin := origin) a ∨
      ∃ j, (capped read route apart).vertex i.castSucc = (route.primalTrackPath (forest read a)).vertex j :=
    CheckerboardContourRoute.primalCappedPath_beforeLast _ _ _ _ _ i
  exact reads.imp id (fun ⟨j,address⟩ =>
    address.symm ▸ CheckerboardLeafPetalRoutes.rawPath_vertex_mem route (forest read a) j)

include read in
private theorem primal_kept {a b : Fin current.dartCount} (route : routeType well valid origin state.2 a b)
    (apart : name (well := well) (origin := origin) a ≠ name (well := well) (origin := origin) b)
    (i : Fin (2*route.count+2)) :
    ((capped read route apart).step i).1 ∈
      (checkerboardLivePrimalTrackGraph (well := well) (valid := valid) origin state.2).edges := by
  rcases CheckerboardContourRoute.primalCappedPath_steps route (forest read a) apart
    (fun used => read.contours.fresh a (Or.inl used.1)) (fun used => read.contours.fresh b (Or.inl used.1)) i with
    atStart | atFinish | ⟨e,whereFrom,onTree⟩
  · rw [show ((capped read route apart).step i).1 = _ from atStart]
    exact Or.inl ⟨a,rfl⟩
  · rw [show ((capped read route apart).step i).1 = _ from atFinish]
    exact Or.inl ⟨b,rfl⟩
  · rw [show ((capped read route apart).step i).1 = _ from whereFrom]
    exact Or.inr ⟨v (valid := valid) a,onTree⟩

include read in
private theorem kept (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    {a b : Fin current.dartCount} (route : routeType well valid origin state.2 a b)
    (apart : name (well := well) (origin := origin) a ≠ name (well := well) (origin := origin) b)
    (i : Fin (2*route.count+2)) :
    ((capped read route apart).step i).1 ∈ (checkerboardLiveTrackGraph (well := well) origin colour state.2).edges := by
  rcases primal_kept read route apart i with outer | tree
  · exact Or.inl (Or.inl outer)
  · exact Or.inr (Or.inl tree)

variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (two : TwoDartCycle (f (valid := valid)) d)

/-- Join the two actual primal rim paths into a simple directed
cycle on the original retained tracks. -/
def rimCycle : DirectedSimpleCycle (source.checkerboardTrackGraph well) := by
  let P := routes.firstPath read mate different
  let Q := routes.secondPath read mate different
  have first : (@q current valid).SameCycle (firstStart d) d := ⟨1,by rw [zpow_one]; exact two.second_to_first⟩
  have distinct : v (valid := valid) (firstStart d) ≠ v (valid := valid) (secondStart d) :=
    fun same => colour.mate_at_differentVertex d (first.symm.trans (Quotient.exact same))
  have apartTrees : Disjoint (tree (well := well) (valid := valid) (origin := origin) (state := state) (firstStart d)).vertices
      (tree (well := well) (valid := valid) (origin := origin) (state := state) (secondStart d)).vertices := by
    refine Set.disjoint_left.mpr (fun x onFirst onSecond => ?_)
    have A := read.liveVertexTree_component (v (valid := valid) (firstStart d)) x onFirst
    have B := read.liveVertexTree_component (v (valid := valid) (secondStart d)) x onSecond
    exact distinct (read.primal.componentEmbedding.injective (Option.some.inj (A.symm.trans B)))
  have offTree (flag a : Fin current.dartCount) :
      point (well := well) (origin := origin) flag ∉
        (tree (well := well) (valid := valid) (origin := origin) (state := state) a).vertices := by
    intro used
    apply read.contours.fresh flag
    exact Or.inl (checkerboardPrimalSteinerTree_point_shape _ _ (point (well := well) (origin := origin) flag) used)
  have ends := (routes.firstPath_finish read mate different).trans (routes.secondPath_start read mate different).symm
  have returns := (routes.secondPath_finish read mate different).trans (routes.firstPath_start read mate different).symm
  have apart (i : Fin (2*routes.first.count+2)) (j : Fin (2*routes.second.count+2)) :
      P.vertex i.castSucc ≠ Q.vertex j.castSucc := by
    intro same
    rcases cropped read routes.first (firstNames_distinct mate different) i with left | left <;>
      rcases cropped read routes.second (secondNames_distinct mate different) j with right | right
    · have both := (left.trans (point_mate mate (current.faceRotation d))).symm.trans
        (same.trans (right.trans (point_mate mate d)))
      exact different (Sum.inl.inj (Sum.inr.inj both.symm))
    · have named := (left.trans (point_mate mate (current.faceRotation d))).symm.trans same
      apply offTree (current.faceRotation d) (secondStart d)
      rw [named]
      exact right
    · have named := (right.trans (point_mate mate d)).symm.trans same.symm
      apply offTree d (firstStart d)
      rw [named]
      exact left
    · exact Set.disjoint_left.mp apartTrees left (same.symm ▸ right)
  exact DirectedSimpleCycle.ofOppositePaths P Q (by omega) (by omega) ends returns apart
    (P.edgeApart_of_oppositePaths Q (by omega) returns apart)

variable (D : MeasuredPlaneDrawing (source.checkerboardTrackRows well))
variable (coherent : (∀ v, (D.row v).Forward) ∨ (∀ v, (D.row v).Backward))

private abbrev cycles (c : DirectedSimpleCycle (source.checkerboardTrackGraph well))
    (i : Fin c.length) (a : source.CheckerboardTrackDart) :=
  height (D.ray (c.dart i)) (D.ray (c.incomingPort i)) < height (D.ray (c.dart i)) (D.ray a) ↔
    ¬ (∀ v, (D.row v).Forward)

private abbrev C := routes.rimCycle read mate different colour two
private abbrev m := 2*routes.first.count+2
private abbrev n := 2*routes.second.count+2
private abbrev arm := checkerboardTrackPrimalDart (code := source)

end CheckerboardBigonPrimalRoutes
end SymPlGH.Source.MapCode
