module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerSorted

/-!
# The leafed sorted query as a pinned plane input of the bipartite double

For an even pinned plane input `J` with pins, the leafed sorted query with the pins of `J` at
their old vertices on the left colours is a pinned plane input of the double
(`PinnedFaceInput.sortedInput`): the pins lie on one face of the rotation obtained by deleting an
apex placed below the boundary axis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open scoped Classical

namespace PinnedFaceInput

variable {q : ℕ} (J : PinnedFaceInput q)
  (even : ∀ v, Even ((codeGraph J.graph J.valid).selectedDegree Finset.univ v)) (period T₂ : ℕ)

include even in
/-- The face of the prescribed dart has a black neighbour: some visit exists. -/
theorem nonempty_visit :
    letI := J.roots even
    Nonempty (DisplacedBlackVisit (J.rotation.rotation * reversePerm (Fin J.graph.edges.length))
      (centralBlack J.rotation J.face)) := by
  let _ := J.roots even
  have hc := centralBlack_flip J.rotation (checkerboard_succeeds_of_even J even) J.face J.face
  have hblack : ∃ d, centralBlack J.rotation J.face d = true := by
    by_cases h : centralBlack J.rotation J.face J.face = true
    · exact ⟨_, h⟩
    · refine ⟨(J.face.1, !J.face.2), ?_⟩
      rw [hc]; simpa using h
  obtain ⟨d, hd⟩ := hblack
  obtain ⟨v, -⟩ := (displacedBlackVisitRead_bijective _ _ (J.centralBlack_faceRotation even)).2
      ⟨d, hd⟩
  exact ⟨v⟩

theorem replicate_length_ge (g : SymPlGH.TwoSorted.GraphCode) (count : Fin g.edges.length → ℕ)
    (pos : ∀ e, 0 < count e) : g.edges.length ≤
        (g.replicateEdgeOccurrences count).edges.length := by
  have := Fintype.card_congr (g.replicatedEdgeEquiv count)
  rw [Fintype.card_fin, Fintype.card_sigma] at this
  rw [← this]
  calc g.edges.length = ∑ _e : Fin g.edges.length, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun e _ => by rw [Fintype.card_fin]; exact pos e

include even in
theorem leafQuery_edges_pos (hp : 2 ≤ period) :
    0 < (Double.code (J.leafQuery even period T₂)).edges.length := by
  let _ := J.roots even
  obtain ⟨v⟩ := J.nonempty_visit even
  let r := J.readJ even
  have h1 : 0 < (reverseFaceEmittedCode (paidOut J.rotation (centralBlack J.rotation J.face)
      (J.centralBlack_faceRotation even)
      (centralDisplacedBlackOrbit J.rotation (checkerboard_succeeds_of_even J even) J.face)
      (centralVisitEdgeEquiv J.rotation (checkerboard_succeeds_of_even J even) J.face)
          noSigns)).edges.length :=
    Fin.pos_iff_nonempty.mpr ⟨r.codeEdge (.inl (v, false))⟩
  have h2 := replicate_length_ge _ (fun e => if
      ((r.flagged (J.drawJ even period)).flag e) then period - 1 else 1)
    (fun e => by split_ifs <;> omega)
  rw [Double.code_length]
  change 0 < (Leaves.withLeaves _ _).edges.length
  rw [Leaves.withLeaves_length]
  exact lt_of_lt_of_le h1 (h2.trans (Nat.le_add_right _ _))

theorem sortedPins_pos (hpin : J.pins ≠ []) : 0 < J.sortedPins.length := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hpin
  have : p.1 ∈ J.sortedPins := (J.mem_sortedPins _).mpr ((J.mem_pinnedVertices _).mpr ⟨p.2, hp⟩)
  exact List.length_pos_of_mem this

/-- The ports, indexed from zero to the last. -/
abbrev sortedPorts (hpin : J.pins ≠ []) :
    Fin (J.sortedPins.length - 1 + 1) ↪ Fin (J.leafQuery even period T₂).leftVertices :=
  (finCongr (by have := J.sortedPins_pos hpin; omega)).toEmbedding.trans
      (J.queryPorts even period T₂)

/-- The drawing of the leafed query with the ports in order on its axis. -/
def sortedDrawing (hpin : J.pins ≠ []) :
    SymPlGH.OrderedPortDrawing (toPlanarHomGraph
        ((J.leafQuery even period T₂).toGraph (J.leafQuery_valid even period T₂)))
      ((J.sortedPorts even period T₂ hpin).trans Function.Embedding.inl) :=
  let hb := Classical.choose_spec (J.leafQuery_ordered even period T₂)
  let d := Classical.choose hb
  have hd := Classical.choose_spec hb
  { drawing := d
    nonnegative := hd.1
    curves := hd.2.1
    axis := fun i => hd.2.2.1 _
    order := hd.2.2.2.comp (Fin.cast_strictMono (by have := J.sortedPins_pos hpin; omega)) }

/-- The pins of `J` at their old vertices, on the left colours of the double with `o` right
colours. -/
def sortedPins' (o : ℕ) : List (Fin ((J.leafQuery even period T₂).leftVertices +
    (J.leafQuery even period T₂).rightVertices) × Fin (q + o)) :=
  J.pins.map fun p => (Fin.castAdd _ ((J.readJ even).left (.inl p.1)), Fin.castAdd o p.2)

theorem sortedPins'_ports (hpin : J.pins ≠ []) (o : ℕ) :
    ∀ x ∈ J.sortedPins' even period T₂ o, ∃ i, x.1 = Fin.castAdd _
        (J.sortedPorts even period T₂ hpin i) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hv : p.1 ∈ J.sortedPins := (J.mem_sortedPins _).mpr ((J.mem_pinnedVertices _).mpr ⟨p.2, hp⟩)
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
  refine ⟨Fin.cast (by have := J.sortedPins_pos hpin; omega) ⟨j, hj⟩, ?_⟩
  have e : J.facePorts ⟨j, hj⟩ =
      p.1 := by rw [facePorts_apply, pinAt, List.getD_eq_getElem _ _ hj, hjv]
  rw [← e]
  rfl

/-- **The pinned sorted input**: the leafed sorted query of `J` as a pinned plane input of the
bipartite double, the pins of `J` at their old vertices. -/
def sortedInput (hp : 2 ≤ period) (hpin : J.pins ≠ []) (o : ℕ) : PinnedFaceInput (q + o) :=
  Double.outInput (J.leafQuery_valid even period T₂) (J.sortedPorts even period T₂ hpin)
    (J.leafQuery_connected even period T₂ hp) (J.leafQuery_edges_pos even period T₂ hp)
    (J.sortedDrawing even period T₂ hpin) (J.sortedPins' even period T₂ o)
    (J.sortedPins'_ports even period T₂ hpin o)

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
