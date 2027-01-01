module

public import SymPlGH.Problem.SplitOccurrencePath
public import SymPlGH.Source.Checkerboard.CheckerboardLiveFaceContourRoute
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation

/-!
# The ordered contour route is a path on literal original tracks

Each crossed forest edge contributes its two distinct original
halves, in that order. The intermediate point is the same original
edge midpoint in the stored track graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardContourRoute

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn

variable {source : MapCode} {well : source.WellFormed}
variable {used : Set source.CanonicalEdgeDart} {ports : Set (Fin source.dartCount)}
variable {start finish : Fin source.dartCount}

abbrev p_checkerboardContourTrackPaths := source.rotationPermutation well
abbrev face_checkerboardContourTrackPaths := @p_checkerboardContourTrackPaths source well * source.pairingPermutation well

section Primal

variable (route : CheckerboardContourRoute well (@p_checkerboardContourTrackPaths source well) used ports start finish)
variable (forest : NamedEdgeForest (source.checkerboardEdgeSource (@p_checkerboardContourTrackPaths source well))
  (source.checkerboardEdgeTarget (@p_checkerboardContourTrackPaths source well)) used)

/-- The ordered vertex-tree path uses the literal original
half-edge tracks on each side of every kept midpoint. -/
def primalTrackPath : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*route.count) :=
  NumberedOccurrencePath.ofSplitEdges (fun i => source.checkerboardVertexPoint well (route.incoming i))
    (fun i => source.checkerboardMidpoint well (route.outgoing i.castSucc))
    (fun i => checkerboardTrackVertexDart (route.outgoing i.castSucc))
    (fun i => checkerboardTrackPrimalDart (route.incoming i.succ))
    (fun _ _ equal => route.orbit_injective forest (Sum.inl.inj equal))
    (fun _ _ equal => route.distinct (Sum.inl.inj (Sum.inr.inj equal)))
    (fun _ _ => Sum.inl_ne_inr)
    (fun i => by
      change (source.checkerboardVertexPoint well (route.outgoing i.castSucc),_) =
        (source.checkerboardVertexPoint well (route.incoming i.castSucc),_)
      rw [checkerboardVertexPoint,route.local_orbit]
      rfl)
    (fun i => by
      change (source.checkerboardMidpoint well (route.incoming i.succ),_) =
        (source.checkerboardMidpoint well (route.outgoing i.castSucc),_)
      rw [route.crosses,source.checkerboardMidpoint_mate]
      rfl)

/-- The primal track path visits the route's vertices at even steps. -/
theorem primalTrackPath_vertex (i : Fin (route.count+1)) :
    (route.primalTrackPath forest).vertex ⟨2*i.val,by have := i.isLt; omega⟩ =
      source.checkerboardVertexPoint well (route.incoming i) :=
  NumberedOccurrencePath.ofSplitEdges_vertex_even _ _ _ _ _ _ _ _ _ i

/-- The primal track path starts at the start vertex. -/
theorem primalTrackPath_start :
    (route.primalTrackPath forest).vertex 0 = source.checkerboardVertexPoint well start := by
  rw [show (0 : Fin (2*route.count+1)) = ⟨2*(0 : Fin (route.count+1)).val,by omega⟩ from rfl,
    primalTrackPath_vertex,route.first]

/-- The primal track path ends at the vertex point of the route's finish. -/
theorem primalTrackPath_finish :
    (route.primalTrackPath forest).vertex (Fin.last (2*route.count)) = source.checkerboardVertexPoint well finish := by
  rw [show Fin.last (2*route.count) = ⟨2*(Fin.last route.count).val,by have := (Fin.last route.count).isLt; omega⟩ from rfl,
    primalTrackPath_vertex]
  exact (congrArg Sum.inl (route.local_orbit (Fin.last route.count)).symm).trans
    (congrArg (source.checkerboardVertexPoint well) route.last)

/-- Each step of the primal track path uses a primal dart. -/
theorem primalTrackPath_used (i : Fin (2*route.count)) :
    ∃ a, ((route.primalTrackPath forest).step i).1 = Sum.inl a ∧ source.checkerboardEdgeName well a ∈ used := by
  apply NumberedOccurrencePath.ofSplitEdges_step_mem _ _ _ _ _ _ _ _ _
    {e | ∃ a, e = Sum.inl a ∧ source.checkerboardEdgeName well a ∈ used} _ _ i
  · intro j
    exact ⟨_,rfl,route.uses j⟩
  · intro j
    refine ⟨_,rfl,?_⟩
    rw [route.crosses,source.checkerboardEdgeName_mate]
    exact route.uses j

end Primal

section Dual

variable (route : CheckerboardContourRoute well (@face_checkerboardContourTrackPaths source well).symm used ports start finish)
variable (forest : NamedEdgeForest (source.checkerboardEdgeSource (@face_checkerboardContourTrackPaths source well))
  (source.checkerboardEdgeTarget (@face_checkerboardContourTrackPaths source well)) used)

/-- The ordered black-host path uses the face-side track of
each original dart and the face-side track of its stored mate. -/
def dualTrackPath : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*route.count) :=
  NumberedOccurrencePath.ofSplitEdges (fun i => source.checkerboardFacePoint well (route.incoming i))
    (fun i => source.checkerboardMidpoint well (route.outgoing i.castSucc))
    (fun i => checkerboardTrackFaceDart (route.outgoing i.castSucc))
    (fun i => checkerboardTrackDualDart (route.incoming i.succ))
    (fun _ _ equal => route.orbit_injective (checkerboardNamedEdgeForest_reverse _ _ forest)
      (congrArg (checkerboardReverseOrbit (@face_checkerboardContourTrackPaths source well)) (Sum.inr.inj (Sum.inr.inj equal))))
    (fun _ _ equal => route.distinct (Sum.inl.inj (Sum.inr.inj equal)))
    (fun _ _ equal => Sum.inr_ne_inl (Sum.inr.inj equal))
    (fun i => by
      change (source.checkerboardFacePoint well (route.outgoing i.castSucc),_) =
        (source.checkerboardFacePoint well (route.incoming i.castSucc),_)
      let flip := checkerboardReverseOrbit (@face_checkerboardContourTrackPaths source well)
      have same : (⟦route.outgoing i.castSucc⟧ : OrbitQuotient (@face_checkerboardContourTrackPaths source well)) = ⟦route.incoming i.castSucc⟧ :=
        flip.injective (show flip (⟦route.outgoing i.castSucc⟧ : OrbitQuotient (@face_checkerboardContourTrackPaths source well)) =
          flip ⟦route.incoming i.castSucc⟧ from route.local_orbit i.castSucc)
      exact congrArg (fun f => (Sum.inr (Sum.inr f),source.checkerboardMidpoint well (route.outgoing i.castSucc))) same)
    (fun i => by
      change (source.checkerboardMidpoint well (route.incoming i.succ),_) =
        (source.checkerboardMidpoint well (route.outgoing i.castSucc),_)
      rw [route.crosses,source.checkerboardMidpoint_mate]
      rfl)

/-- Vertex `2 * i` of the dual track path is the checkerboard face point of the incoming edge
    `route.incoming i`. -/
theorem dualTrackPath_vertex (i : Fin (route.count+1)) :
    (route.dualTrackPath forest).vertex ⟨2*i.val,by have := i.isLt; omega⟩ =
      source.checkerboardFacePoint well (route.incoming i) :=
  NumberedOccurrencePath.ofSplitEdges_vertex_even _ _ _ _ _ _ _ _ _ i

/-- The dual track path starts at the face point of the route's start. -/
theorem dualTrackPath_start :
    (route.dualTrackPath forest).vertex 0 = source.checkerboardFacePoint well start := by
  rw [show (0 : Fin (2*route.count+1)) = ⟨2*(0 : Fin (route.count+1)).val,by omega⟩ from rfl,
    dualTrackPath_vertex,route.first]

/-- The dual track path ends at the face point of the route's finish. -/
theorem dualTrackPath_finish :
    (route.dualTrackPath forest).vertex (Fin.last (2*route.count)) = source.checkerboardFacePoint well finish := by
  rw [show Fin.last (2*route.count) = ⟨2*(Fin.last route.count).val,by have := (Fin.last route.count).isLt; omega⟩ from rfl,
    dualTrackPath_vertex]
  let flip := checkerboardReverseOrbit (@face_checkerboardContourTrackPaths source well)
  have same : (⟦route.incoming (Fin.last route.count)⟧ : OrbitQuotient (@face_checkerboardContourTrackPaths source well)) =
      ⟦route.outgoing (Fin.last route.count)⟧ :=
    flip.injective (show flip (⟦route.incoming (Fin.last route.count)⟧ : OrbitQuotient (@face_checkerboardContourTrackPaths source well)) =
      flip ⟦route.outgoing (Fin.last route.count)⟧ from (route.local_orbit (Fin.last route.count)).symm)
  exact (congrArg (fun f => Sum.inr (Sum.inr f)) same).trans
    (congrArg (source.checkerboardFacePoint well) route.last)

/-- Every step of the dual track path is a dual dart `Sum.inr a` whose checkerboard edge name lies
    in `used`. -/
theorem dualTrackPath_used (i : Fin (2*route.count)) :
    ∃ a, ((route.dualTrackPath forest).step i).1 = Sum.inr a ∧ source.checkerboardEdgeName well a ∈ used := by
  apply NumberedOccurrencePath.ofSplitEdges_step_mem _ _ _ _ _ _ _ _ _
    {e | ∃ a, e = Sum.inr a ∧ source.checkerboardEdgeName well a ∈ used} _ _ i
  · intro j
    exact ⟨_,rfl,route.uses j⟩
  · intro j
    refine ⟨_,rfl,?_⟩
    rw [route.crosses,source.checkerboardEdgeName_mate]
    exact route.uses j

end Dual

end SymPlGH.Source.MapCode.CheckerboardContourRoute
