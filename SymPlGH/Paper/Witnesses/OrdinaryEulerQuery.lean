module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerPorts
public import SymPlGH.Paper.Witnesses.OrdinaryEulerConnected
public import SymPlGH.Paper.Witnesses.OneFaceEmbedPlane

/-!
# The sorted query of an even pinned plane input

For a pinned plane input `J` with all degrees even, colour its faces with the prescribed face
white and replace the black faces (Lemma 16.7). The printed query (`queryJ`) has
a drawing with the pinned vertices, in the order of the prescribed face, on its boundary axis
(`queryJ_ordered`), and it is connected (`queryJ_connected`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing PlanarHom.FinitePermutationCycles
open scoped Classical

namespace PinnedFaceInput

variable {q : ℕ} (J : PinnedFaceInput q)
  (even : ∀ v, Even ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) (period : ℕ)

/-- The orbit roots of the black faces of `J`. -/
abbrev roots : DisplacedBlackOrbitRoots (J.rotation.rotation * reversePerm
    (Fin J.graph.edges.length))
    (centralBlack J.rotation J.face) :=
  centralDisplacedBlackRoots J.rotation (checkerboard_succeeds_of_even J even) J.face

include even in
/-- The central black colouring of `J` is constant along the faces of its rotation. -/
theorem centralBlack_faceRotation (d : Dart (Fin J.graph.edges.length)) :
    centralBlack J.rotation J.face
        ((J.rotation.rotation * reversePerm (Fin J.graph.edges.length)) d) =
      centralBlack J.rotation J.face d :=
  centralBlack_face J.rotation (checkerboard_succeeds_of_even J even) J.face d

theorem euler_count : J.graph.vertices + count J.rotation.facePerm = Fintype.card
    (Fin J.graph.edges.length) + 2 := by
  rw [Fintype.card_fin]
  change _ + Nat.card _ = _
  rw [Nat.card_eq_fintype_card]
  exact J.genusZero J.edges_pos

include even in
theorem faceRoot_white : centralBlack J.rotation J.face J.faceRoot = false := by
  rw [← centralBlack_face J.rotation (checkerboard_succeeds_of_even J even) J.face J.faceRoot]
  have h1 : (J.rotation.rotation * reversePerm (Fin J.graph.edges.length)) J.faceRoot = J.face :=
    J.rotation.facePerm.apply_symm_apply J.face
  rw [h1]
  exact centralBlack_self J.rotation J.face

/-- The emission read of the replacement of `J`. -/
abbrev readJ :=
  letI := J.roots even
  paidRead J.rotation (centralBlack J.rotation J.face) (J.centralBlack_faceRotation even)
    (centralDisplacedBlackOrbit J.rotation (checkerboard_succeeds_of_even J even) J.face)
    (centralVisitEdgeEquiv J.rotation (checkerboard_succeeds_of_even J even) J.face) noSigns

theorem exists_drawing :
    letI := J.roots even
    ∃ D : PlaneDrawing (reversePaidFaceGraph
        (reverseBlackFaceSign J.rotation (centralBlack J.rotation J.face)
            (J.centralBlack_faceRotation even) noSigns)
        (reverseBlackFaceArrival (R := J.rotation) (centralBlack J.rotation J.face)
            (J.centralBlack_faceRotation even))).graph,
      (((J.readJ even).flagged D).replicateEdges 1 (period - 1)).HasOrderedBoundary
        ((J.facePorts.trans (Function.Embedding.inl.trans (J.readJ even).left.toEmbedding)).trans
          Function.Embedding.inl) := by
  let _ := J.roots even
  exact exists_paidQuery_orderedBoundary J.rotation (centralBlack J.rotation J.face)
      (J.centralBlack_faceRotation even)
    (centralDisplacedBlackOrbit J.rotation (checkerboard_succeeds_of_even J even) J.face)
    (centralVisitEdgeEquiv J.rotation (checkerboard_succeeds_of_even J even) J.face) noSigns
    J.connected J.faceRoot J.euler_count (J.faceRoot_white even) J.facePick J.facePick_strictMono
    J.facePick_distinct period

/-- A placement of the printed graph keeping the pins in order. -/
def drawJ :=
  letI := J.roots even
  Classical.choose (J.exists_drawing even period)

/-- **The sorted query of `J`**: the printed graph of the replacement, with the conjugate arms
replaced by bundles of `period - 1` parallel edges. -/
def queryJ : PlaneInput := ((J.readJ even).flagged (J.drawJ even period)).replicateEdges 1
    (period - 1)

theorem queryJ_ordered : (J.queryJ even period).HasOrderedBoundary
    ((J.facePorts.trans (Function.Embedding.inl.trans (J.readJ even).left.toEmbedding)).trans
      Function.Embedding.inl) :=
  letI := J.roots even
  Classical.choose_spec (J.exists_drawing even period)

/-- Copies of edges keep a graph connected when every edge has a copy. -/
theorem replicate_connected {V E : Type} [Fintype E] (H : PlanarHom.MultiGraph V E) (count : E → ℕ)
    (pos : ∀ e, 0 < count e) [Fintype (Σ e : E, Fin (count e))]
    (h : ∀ u v, H.componentSetoid Finset.univ u v) :
    ∀ u v, (H.replicateOccurrences count).componentSetoid Finset.univ u v := by
  intro u v
  induction h u v with
  | rel x y hxy =>
    obtain ⟨e, -, rfl, rfl⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨⟨e, ⟨0, pos e⟩⟩, Finset.mem_univ _, rfl, rfl⟩
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂

include even in
/-- The paid face graph of `J` is connected. -/
theorem paidGraph_connected :
    letI := J.roots even
    ∀ u v, (reversePaidFaceGraph
        (reverseBlackFaceSign J.rotation (centralBlack J.rotation J.face)
            (J.centralBlack_faceRotation even) noSigns)
        (reverseBlackFaceArrival (R := J.rotation) (centralBlack J.rotation J.face)
          (J.centralBlack_faceRotation even))).graph.componentSetoid Finset.univ u v := by
  let _ := J.roots even
  refine paid_connected _ _ ?_ (codeGraph J.graph J.valid) J.connected
    (blackFace_cover J.rotation (centralBlack J.rotation J.face) (J.centralBlack_faceRotation even)
      (centralBlack_reverse J.rotation (checkerboard_succeeds_of_even J even) J.face))
  intro o j
  simp [ReverseFaceKeepsColumn, reverseBlackFaceSign, noSigns]

include even in
/-- **The sorted query is connected** when every bundle is nonempty. -/
theorem queryJ_connected (hp : 2 ≤ period) (valid : (J.queryJ even period).val.Valid) :
    ∀ u v, (toPlanarHomGraph ((J.queryJ even period).val.toGraph valid)).componentSetoid
      Finset.univ u v := by
  let _ := J.roots even
  let r := J.readJ even
  let fl := r.flagged (J.drawJ even period)
  have h1 := connected_of_incidenceEquiv r.incidence (J.paidGraph_connected even)
  have h2 := replicate_connected _ (fun e => if fl.flag e then period - 1 else 1)
    (fun e => by split_ifs <;> omega) h1
  exact connected_of_incidenceEquiv (fl.val.1.val.replicatedIncidenceEquiv r.valid _) h2

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
