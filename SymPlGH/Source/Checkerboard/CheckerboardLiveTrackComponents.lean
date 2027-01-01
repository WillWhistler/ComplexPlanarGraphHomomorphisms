module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackGraph

/-!
# Original component labels on the live trees

Every point of a live vertex tree reads the same primal component.
Every point of a live black-face tree reads the same dual component.
Distinct current vertex trees, and distinct current face trees, have
disjoint images in the common original drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom PlanarHom.MultiGraph

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

abbrev CheckerboardLiveTrackComponents.p := source.rotationPermutation well
open CheckerboardLiveTrackComponents
abbrev CheckerboardLiveTrackComponents.f := @p source well * source.pairingPermutation well
abbrev CheckerboardLiveTrackComponents.q := current.rotationPermutation valid
abbrev CheckerboardLiveTrackComponents.g := @q current valid * current.pairingPermutation valid

/-- Component at a primal point, using the source endpoint at a midpoint. -/
def checkerboardPrimalPointComponent (well : source.WellFormed)
    (selected : Set source.CanonicalEdgeDart) :
    source.CheckerboardTrackPoint well → Option (source.CheckerboardForestComponent (@p source well) selected)
  | .inl v => some ⟦v⟧
  | .inr (.inl e) => some ⟦source.checkerboardEdgeSource (@p source well) e⟧
  | .inr (.inr _) => none

/-- Component at a dual point, using the source face at a midpoint. -/
def checkerboardDualPointComponent (well : source.WellFormed)
    (selected : Set source.CanonicalEdgeDart) :
    source.CheckerboardTrackPoint well → Option (source.CheckerboardForestComponent (@f source well) selected)
  | .inl _ => none
  | .inr (.inl e) => some ⟦source.checkerboardEdgeSource (@f source well) e⟧
  | .inr (.inr u) => some ⟦u⟧

private theorem forestClass_at_trackEnd (p : Perm (Fin source.dartCount))
    (selected : Set source.CanonicalEdgeDart) (d : Fin source.dartCount)
    (used : source.checkerboardEdgeName well d ∈ selected) :
    source.checkerboardForestClass p selected d =
      (⟦source.checkerboardEdgeSource p (source.checkerboardEdgeName well d)⟧ :
        source.CheckerboardForestComponent p selected) := by
  have ends := source.checkerboardEdgeName_ends p well d
  change (⟦(⟦d⟧ : OrbitQuotient p)⟧ : source.CheckerboardForestComponent p selected) = _
  rcases ends with ⟨first,_⟩ | ⟨_,first⟩
  · rw [first]
  · rw [← first]
    exact (Quotient.sound (EqvGen.rel _ _ ⟨source.checkerboardEdgeName well d,used,rfl,rfl⟩)).symm

private theorem equal_of_reachable {V E L : Type*} {graph : MultiGraph V E}
    (subgraph : SelectedSubgraph graph) (label : V → L)
    (step : ∀ e ∈ subgraph.edges, label (graph.src e) = label (graph.dst e))
    {x y : V} (path : subgraph.Reachable x y) : label x = label y := by
  induction path with
  | refl _ _ => rfl
  | forward e used => exact step e used
  | backward e used => exact (step e used).symm
  | trans _ _ first second => exact first.trans second

variable (read : source.CheckerboardForestRead well state current valid origin)

/-- A point of the live vertex tree lies in the vertex's component. -/
theorem CheckerboardForestRead.liveVertexTree_component (v : OrbitQuotient (@q current valid))
    (x : source.CheckerboardTrackPoint well)
    (inside : x ∈ (checkerboardLiveVertexTree (well := well) origin state.2 v).vertices) :
    checkerboardPrimalPointComponent well (source.checkerboardPrimalEdges state.2) x =
      some (read.primal.componentEmbedding v) := by
  let S := checkerboardLiveVertexTree (well := well) origin state.2 v
  let P := source.checkerboardPrimalEdges state.2
  let label := checkerboardPrimalPointComponent well P
  obtain ⟨_,⟨d,on_orbit,rfl⟩,path⟩ := checkerboardPrimalSteinerTree_to_terminal well _ _
    read.primal.forest (CheckerboardForestRead.vertexTerminals_connected origin read v) x inside
  have start : label (source.checkerboardVertexPoint well (origin d)) =
      some (read.primal.componentEmbedding v) := by
    rw [← on_orbit,CheckerboardOrbitForest.componentEmbedding_mk]
    rfl
  have keeps (a : source.CheckerboardTrack) (use : a ∈ S.edges) :
      label ((source.checkerboardTrackGraph well).src a) = label ((source.checkerboardTrackGraph well).dst a) := by
    rcases a with d | d
    · have named : source.checkerboardEdgeName well d ∈ P :=
        checkerboardPrimalSteinerTree_edges well state.2 _ use
      exact congrArg some (forestClass_at_trackEnd (@p source well) P d named)
    · exact False.elim use
  exact (equal_of_reachable S label keeps path).symm.trans start

/-- Every vertex of a dual Steiner tree reads the class of its
connected terminal family in the original dual forest. -/
theorem checkerboardDualSteinerTree_component
    (selected : Set source.CanonicalEdgeDart) (terminals : Set (OrbitQuotient (@f source well)))
    (forest : NamedEdgeForest (source.checkerboardEdgeSource (@f source well))
      (source.checkerboardEdgeTarget (@f source well)) selected)
    (component : source.CheckerboardForestComponent (@f source well) selected)
    (terminalClass : ∀ u ∈ terminals, (⟦u⟧ : source.CheckerboardForestComponent (@f source well) selected) = component)
    (x : source.CheckerboardTrackPoint well)
    (inside : x ∈ (checkerboardDualSteinerTree well selected terminals).vertices) :
    checkerboardDualPointComponent well selected x = some component := by
  let S := checkerboardDualSteinerTree well selected terminals
  let label := checkerboardDualPointComponent well selected
  have connected (a : OrbitQuotient (@f source well)) (first : a ∈ terminals)
      (b : OrbitQuotient (@f source well)) (second : b ∈ terminals) :
      NamedEdgeConnected (source.checkerboardEdgeSource (@f source well))
        (source.checkerboardEdgeTarget (@f source well)) selected a b :=
    Quotient.exact ((terminalClass a first).trans (terminalClass b second).symm)
  obtain ⟨a,inTerminals,path⟩ := checkerboardDualSteinerTree_to_terminal well selected terminals
    forest connected x inside
  have start : label (.inr (.inr a)) = some component := congrArg some (terminalClass a inTerminals)
  have keeps (track : source.CheckerboardTrack) (use : track ∈ S.edges) :
      label ((source.checkerboardTrackGraph well).src track) =
      label ((source.checkerboardTrackGraph well).dst track) := by
    rcases track with d | d
    · exact False.elim use
    · have chosen : source.checkerboardEdgeName well d ∈ selected := use.1
      exact congrArg some (forestClass_at_trackEnd (@f source well) selected d chosen).symm
  exact (equal_of_reachable S label keeps path).symm.trans start

/-- A point of the live face tree lies in the face's component. -/
theorem CheckerboardForestRead.liveFaceTree_component
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (u : OrbitQuotient (@g current valid)) (x : source.CheckerboardTrackPoint well)
    (inside : x ∈ (checkerboardLiveFaceTree (well := well) origin colour state.2 u).vertices) :
    checkerboardDualPointComponent well (source.checkerboardDualEdges state.2) x =
      some (read.dual.componentEmbedding u) := by

  apply checkerboardDualSteinerTree_component (source.checkerboardDualEdges state.2)
    (checkerboardLiveFaceTerminals origin colour u) read.dual.forest _ _ x inside
  rintro _ ⟨d,_,on_orbit,rfl⟩
  rw [← on_orbit,CheckerboardOrbitForest.componentEmbedding_mk]
  rfl

/-- Every vertex of the primal Steiner tree is a vertex point or an edge point of an edge in `P`,
    never a face point. -/
theorem checkerboardPrimalSteinerTree_point_shape (P : Set source.CanonicalEdgeDart)
    (terminals : Set (OrbitQuotient (@p source well))) (x : source.CheckerboardTrackPoint well)
    (inside : x ∈ (checkerboardPrimalSteinerTree well P terminals).vertices) :
    match x with
    | .inl _ => True
    | .inr (.inl e) => e ∈ P
    | .inr (.inr _) => False := by
  rcases inside with ⟨_,_,rfl⟩ | ⟨a,used,endpoint⟩
  · trivial
  · rcases a with a | a
    · rcases endpoint with rfl | rfl
      · trivial
      · exact used.1
    · exact False.elim used

/-- The selected dual tree has only its named face centres and
midpoints of its own selected edge names. -/
theorem checkerboardDualSteinerTree_point_shape (D : Set source.CanonicalEdgeDart)
    (terminals : Set (OrbitQuotient (@f source well))) (x : source.CheckerboardTrackPoint well)
    (inside : x ∈ (checkerboardDualSteinerTree well D terminals).vertices) :
    match x with
    | .inl _ => False
    | .inr (.inl e) => e ∈ D
    | .inr (.inr _) => True := by
  rcases inside with ⟨_,_,rfl⟩ | ⟨a,used,endpoint⟩
  · trivial
  · rcases a with a | a
    · exact False.elim used
    · rcases endpoint with rfl | rfl
      · exact used.1
      · trivial

end SymPlGH.Source.MapCode
