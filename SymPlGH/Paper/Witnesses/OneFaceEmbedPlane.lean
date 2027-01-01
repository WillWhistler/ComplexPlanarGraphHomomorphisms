module

public import SymPlGH.Paper.Witnesses.OneFaceEmbedStatement
public import PlanarHom.PlanarityLRGlobalEulerIsolates
public import PlanarHom.RotationRowsEulerTransport
public import PlanarHom.GraphComponentConnectivity
public import SymPlGH.Paper.Witnesses.IncidenceConnected

/-!
# The plane component of a connected planar mixed code

A connected planar mixed code `c`, with the rotation rows of the left-right
planarity test, is a plane component: its graph code forgets the labels,
the rows are transported along the identification of the two incidence
graphs, connectivity comes from the paths of the support graph, and genus
zero from the global Euler identity of the computed rotation, which for one
component without isolated vertices reads `V + F = E + 2`.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open PlanarHom.Complexity (MixedCode)
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.FinitePermutationCycles

variable {c : MixedCode} {bt ut : ℕ}

theorem mixedGraphCode_edges_length (c : MixedCode) :
    (mixedGraphCode c).edges.length = c.edges.length := by
  simp [mixedGraphCode]

theorem mixedGraphCode_get (c : MixedCode) (e : Fin (mixedGraphCode c).edges.length) :
    (mixedGraphCode c).edges.get e =
      ((c.edges.get (finCongr (mixedGraphCode_edges_length c) e)).1,
        (c.edges.get (finCongr (mixedGraphCode_edges_length c) e)).2.1) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [mixedGraphCode, List.getElem_map]
  rfl

theorem mixedGraphCode_valid (hc : c.Valid bt ut) : (mixedGraphCode c).Valid := by
  intro e
  rw [mixedGraphCode_get]
  have h := hc.1 _ (List.get_mem c.edges (finCongr (mixedGraphCode_edges_length c) e))
  exact ⟨h.1, h.2.1⟩

/-- The incidence graph of a mixed code is the code graph of its graph code. -/
def mixedIncidenceEquiv (hc : c.Valid bt ut) :
    PlanarHom.MultiGraph.IncidenceEquiv (c.toMultiGraph hc)
      (codeGraph (mixedGraphCode c) (mixedGraphCode_valid hc)) where
  vertex := Equiv.refl _
  edge := finCongr (mixedGraphCode_edges_length c).symm
  src_eq e := by
    apply Fin.ext
    change ((mixedGraphCode c).edges.get _).1 = (c.edges.get e).1
    rw [mixedGraphCode_get]
    rfl
  dst_eq e := by
    apply Fin.ext
    change ((mixedGraphCode c).edges.get _).2 = (c.edges.get e).2.1
    rw [mixedGraphCode_get]
    rfl

/-- The computed rotation rows of a mixed code on its code graph. -/
noncomputable def mixedRows (hc : c.Valid bt ut) :
    RotationRows (codeGraph (mixedGraphCode c) (mixedGraphCode_valid hc)) :=
  RotationRows.transport
    (directRotationRows c hc (PlanarHom.PlanarityLRConstraints.decideAligned c).2)
    (mixedIncidenceEquiv hc)

theorem mixedRows_raw (hc : c.Valid bt ut) :
    (List.ofFn (mixedRows hc).row).map (List.map fun a => (a.1.val, a.2)) = embedRows c := by
  have hrow : ∀ w : Fin c.vertices,
      ((mixedRows hc).row w).map (fun a => (a.1.val, a.2)) =
        PlanarHom.PlanarityLRDirect.directRow c
          (PlanarHom.PlanarityLRConstraints.decideAligned c).2 w.val := by
    intro w
    rw [← erase_typedDirectRow c hc _ w]
    change ((typedDirectRow c hc _ w).map (mixedIncidenceEquiv hc).darts).map _ = _
    rw [List.map_map]
    rfl
  rw [List.map_ofFn]
  unfold embedRows
  apply List.ext_getElem
  · simp [mixedGraphCode]
  · intro i h1 h2
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_map, List.getElem_range]
    exact hrow ⟨i, by simpa [mixedGraphCode] using h1⟩

/-! ### Connectivity -/

theorem setoid_of_reach (hc : c.Valid bt ut) {u v : ℕ}
    (h : PlanarHom.GraphComponentCode.Reach c.edges u v) (hu : u < c.vertices)
    (hv : v < c.vertices) :
    (c.toMultiGraph hc).componentSetoid Finset.univ ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | @tail w x _ hadj ih =>
    have hw := (PlanarHom.GraphComponentCode.adjacent_vertices_lt c hc hadj).1
    refine Relation.EqvGen.trans _ _ _ (ih hw) ?_
    obtain ⟨-, e, he, h | h⟩ := hadj
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      exact Relation.EqvGen.rel _ _ ⟨i, Finset.mem_univ _, Fin.ext h.1, Fin.ext h.2⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨i, Finset.mem_univ _, Fin.ext h.1, Fin.ext h.2⟩)

theorem mixed_connected (hc : c.Valid bt ut)
    (hconn : (PlanarHom.GraphComponentCode.support c).Connected) (u v : Fin c.vertices) :
    (c.toMultiGraph hc).componentSetoid Finset.univ u v := by
  have h := (PlanarHom.GraphComponentCode.support_reachable_iff c hc u v).mp
    (hconn.preconnected u v)
  exact setoid_of_reach hc h u.isLt v.isLt

/-! ### Genus zero -/

theorem componentCount_eq_one {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph V E)
    (v₀ : V) (h : ∀ u v, G.componentSetoid Finset.univ u v) :
    G.componentCount Finset.univ = 1 := by
  unfold PlanarHom.MultiGraph.componentCount
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ v₀, fun x => ?_⟩
  induction x using Quotient.inductionOn with
  | h u => exact Quotient.sound (h u v₀)

theorem isolated_card_eq_zero (hc : c.Valid bt ut)
    (hconn : (PlanarHom.GraphComponentCode.support c).Connected)
    (hm : 0 < c.edges.length) :
    Fintype.card {v : Fin c.vertices //
      (c.toMultiGraph hc).selectedDegree Finset.univ v = 0} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨v, hv⟩ => ?_⟩
  have hinc : ∃ e : Fin c.edges.length,
      (c.toMultiGraph hc).src e = v ∨ (c.toMultiGraph hc).dst e = v := by
    let e₀ : Fin c.edges.length := ⟨0, hm⟩
    let u : Fin c.vertices := (c.toMultiGraph hc).src e₀
    have hr := (PlanarHom.GraphComponentCode.support_reachable_iff c hc u v).mp
      (hconn.preconnected u v)
    rcases Relation.ReflTransGen.cases_tail hr with h | ⟨w, -, hadj⟩
    · exact ⟨e₀, Or.inl (Fin.ext h).symm⟩
    · obtain ⟨-, e, he, h | h⟩ := hadj
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
        exact ⟨i, Or.inr (Fin.ext h.2)⟩
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
        exact ⟨i, Or.inl (Fin.ext h.1)⟩
  obtain ⟨e, he⟩ := hinc
  unfold PlanarHom.MultiGraph.selectedDegree at hv
  rw [Finset.sum_eq_zero_iff] at hv
  have h0 := hv e (Finset.mem_univ e)
  rcases he with h | h <;> simp [h] at h0

theorem mixedRows_euler (hp : c.PlanarValid bt ut)
    (hconn : (PlanarHom.GraphComponentCode.support c).Connected)
    (hm : 0 < (mixedGraphCode c).edges.length) :
    (mixedGraphCode c).vertices + Fintype.card (mixedRows hp.1).Face =
      (mixedGraphCode c).edges.length + 2 := by
  have hm' : 0 < c.edges.length := by rwa [mixedGraphCode_edges_length] at hm
  obtain ⟨v₀⟩ := hconn.nonempty
  have heu := planar_global_euler_with_isolates c hp
  rw [isolated_card_eq_zero hp.1 hconn hm',
    componentCount_eq_one _ v₀ (mixed_connected hp.1 hconn)] at heu
  have hf : Fintype.card (mixedRows hp.1).Face =
      count (globalRowFace c hp.1 (directRotationRows c hp.1
        (PlanarHom.PlanarityLRConstraints.decideAligned c).2)) := by
    rw [← Nat.card_eq_fintype_card]
    exact RotationRows.transport_face_count _ _
  rw [hf, mixedGraphCode_edges_length]
  change c.vertices + _ = _
  omega

/-- **The plane component** of a connected planar mixed code: its graph code
with the rotation rows of the left-right planarity test. -/
noncomputable def mixedPlaneComponent (hp : c.PlanarValid bt ut)
    (hconn : (PlanarHom.GraphComponentCode.support c).Connected) : PlaneComponent where
  graph := mixedGraphCode c
  valid := mixedGraphCode_valid hp.1
  rotation := mixedRows hp.1
  connected := connected_of_incidenceEquiv (mixedIncidenceEquiv hp.1) (mixed_connected hp.1 hconn)
  genusZero := mixedRows_euler hp hconn

theorem mixedPlaneComponent_raw (hp : c.PlanarValid bt ut)
    (hconn : (PlanarHom.GraphComponentCode.support c).Connected) :
    (mixedPlaneComponent hp hconn).raw =
      (c.vertices, (mixedGraphCode c).edges, embedRows c) := by
  simp only [PlaneComponent.raw, PlaneComponent.rawRows, mixedPlaneComponent, mixedRows_raw]
  rfl

end SymPlGH.Paper.Witnesses
