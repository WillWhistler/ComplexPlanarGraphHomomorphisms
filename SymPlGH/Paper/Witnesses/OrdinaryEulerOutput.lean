module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerDouble
public import SymPlGH.Paper.Witnesses.OrdinaryEulerApex

/-!
# A genus-zero rotation of the sorted graph with the ports on one face

Let `Q` be a connected two-sorted code with an edge and a drawing with ports `P 0, …, P p` in order
on its boundary axis. The apex code (`Double.apex`) is planar and connected; the rows of the
left-right planarity test give it a genus-zero rotation system (`mixedPlaneComponent`). Deleting
the apex (`Apex.rows`) gives a genus-zero rotation system of `Double.code Q` in which every port
has a corner on the face of the darts next to a spoke (Section 48: the selected pins stay
on one face).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

namespace Double

variable {Q : SymPlGH.TwoSorted.GraphCode} {p : ℕ} (h : Q.Valid)
    (P : Fin (p + 1) ↪ Fin Q.leftVertices)

/-- The apex code as a mixed code. -/
abbrev apexMixed : PlanarHom.Complexity.MixedCode := (apex Q (portList P)).toPlanarHomMixedCode

theorem code_edge_lt (e : Fin (code Q).edges.length) : e.val <
    (apex Q (portList P)).edges.length := by
  rw [apex_length]; omega

theorem apex_src_old (e : Fin (code Q).edges.length) :
    (codeGraph (apex Q (portList P)) (apex_valid' h P)).src ⟨e.val, code_edge_lt P e⟩ =
      ((codeGraph (code Q) (code_valid h)).src e).castSucc := by
  apply Fin.ext
  change ((apex Q (portList P)).edges.get _).1 = ((code Q).edges.get e).1
  rw [List.get_eq_getElem, apex_get_left _ e.isLt]
  rfl

theorem apex_dst_old (e : Fin (code Q).edges.length) :
    (codeGraph (apex Q (portList P)) (apex_valid' h P)).dst ⟨e.val, code_edge_lt P e⟩ =
      ((codeGraph (code Q) (code_valid h)).dst e).castSucc := by
  apply Fin.ext
  change ((apex Q (portList P)).edges.get _).2 = ((code Q).edges.get e).2
  rw [List.get_eq_getElem, apex_get_left _ e.isLt]
  rfl

theorem spoke_lt (i : ℕ) (hi : i < p + 1 + 1) :
    (code Q).edges.length + i < (apex Q (portList P)).edges.length := by
  rw [apex_length, portList_length]; omega

theorem apex_src_spoke (i : ℕ) (hi : i < p + 1 + 1) :
    ((codeGraph (apex Q (portList P)) (apex_valid' h P)).src ⟨_, spoke_lt P i hi⟩).val =
      (portList P)[i]'(by rw [portList_length]; exact hi) := by
  change ((apex Q (portList P)).edges.get _).1 = _
  rw [List.get_eq_getElem, apex_get_right _ (by rw [portList_length]; exact hi)]

theorem apex_dst_spoke (i : ℕ) (hi : i < p + 1 + 1) :
    ((codeGraph (apex Q (portList P)) (apex_valid' h P)).dst ⟨_, spoke_lt P i hi⟩).val =
      Q.leftVertices + Q.rightVertices := by
  change ((apex Q (portList P)).edges.get _).2 = _
  rw [List.get_eq_getElem, apex_get_right _ (by rw [portList_length]; exact hi)]

/-- **The apex code is connected** when the code is. -/
theorem apex_connected (hconn : ∀ u v, (codeGraph (code Q) (code_valid h)).componentSetoid
    Finset.univ u v) :
    ∀ u v, (codeGraph (apex Q (portList P)) (apex_valid' h P)).componentSetoid Finset.univ u v := by
  let A := codeGraph (apex Q (portList P)) (apex_valid' h P)
  have old : ∀ u v : Fin (Q.leftVertices + Q.rightVertices),
      A.componentSetoid Finset.univ u.castSucc v.castSucc := by
    intro u v
    induction hconn u v with
    | rel x y hxy =>
      obtain ⟨e, -, rfl, rfl⟩ := hxy
      exact Relation.EqvGen.rel _ _ ⟨⟨e.val, code_edge_lt P e⟩, Finset.mem_univ _,
        apex_src_old h P e, apex_dst_old h P e⟩
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
  -- the apex is joined to the first port
  let p0 : Fin (Q.leftVertices + Q.rightVertices) := Fin.castAdd _ (P 0)
  have top : A.componentSetoid Finset.univ p0.castSucc (Fin.last _) := by
    refine Relation.EqvGen.rel _ _ ⟨⟨_, spoke_lt P 0 (by omega)⟩, Finset.mem_univ _, ?_, ?_⟩
    · apply Fin.ext
      rw [apex_src_spoke h P 0 (by omega)]
      simp only [Fin.val_castSucc, p0, Fin.val_castAdd]
      exact portList_get P 0 _
    · apply Fin.ext
      rw [apex_dst_spoke h P 0 (by omega)]
      rfl
  have toOld : ∀ w : Fin (Q.leftVertices + Q.rightVertices + 1),
      ∃ u : Fin (Q.leftVertices + Q.rightVertices), A.componentSetoid Finset.univ w u.castSucc := by
    intro w
    refine Fin.lastCases ⟨p0, Setoid.symm' _ top⟩ (fun u => ⟨u, Setoid.refl' _ _⟩) w
  intro w w'
  obtain ⟨u, hu⟩ := toOld w
  obtain ⟨u', hu'⟩ := toOld w'
  exact Setoid.trans' _ (Setoid.trans' _ hu (old u u')) (Setoid.symm' _ hu')

include h in
/-- The apex mixed code is valid. -/
theorem apexMixed_valid : (apexMixed P).Valid 1 0 :=
  (apex Q (portList P)).toPlanarHomMixedCode_valid (apex_valid' h P)

/-- The incidence graph of the apex mixed code is the apex code graph. -/
def apexMixedEquiv :
    IncidenceEquiv ((apexMixed P).toMultiGraph (apexMixed_valid h P))
      (codeGraph (apex Q (portList P)) (apex_valid' h P)) where
  vertex := Equiv.refl _
  edge := finCongr (by simp [GraphCode.toPlanarHomMixedCode])
  src_eq e := by
    apply Fin.ext
    change ((apex Q (portList P)).edges.get _).1 = ((apexMixed P).edges.get e).1
    simp only [apexMixed, GraphCode.toPlanarHomMixedCode, List.get_eq_getElem]
    erw [List.get_eq_getElem, List.getElem_map]
    rfl
  dst_eq e := by
    apply Fin.ext
    change ((apex Q (portList P)).edges.get _).2 = ((apexMixed P).edges.get e).2.1
    simp only [apexMixed, GraphCode.toPlanarHomMixedCode, List.get_eq_getElem]
    erw [List.get_eq_getElem, List.getElem_map]
    rfl

theorem apexMixed_support_connected
    (hconn : ∀ u v, (codeGraph (code Q) (code_valid h)).componentSetoid Finset.univ u v) :
    (PlanarHom.GraphComponentCode.support (apexMixed P)).Connected := by
  have c2 := connected_of_incidenceEquiv (apexMixedEquiv h P).symm (apex_connected h P hconn)
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨0, by simp [apexMixed, GraphCode.toPlanarHomMixedCode, apex]⟩⟩⟩
  exact (PlanarHom.GraphComponentCode.support_reachable_iff _ (apexMixed_valid h P) u v).mpr
    ((PlanarHom.GraphComponentCode.componentSetoid_univ_iff_reach _ (apexMixed_valid h P) u v).mp
        (c2 u v))

theorem apexMixed_planarValid
    (D : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (Q.toGraph h))
        (P.trans Function.Embedding.inl)) :
    (apexMixed P).PlanarValid 1 0 :=
  ((apex Q (portList P)).toPlanarHomMixedCode_planarValid_iff (apex_valid' h P)).mpr
    (fromPlanarHomGraph_isPlane (apex_planar h P D))

/-! ### The rows without the apex -/

/-- The code graph of the apex mixed code. -/
abbrev mixedGraph : PlanarHom.MultiGraph (Fin (Q.leftVertices + Q.rightVertices + 1))
    (Fin (mixedGraphCode (apexMixed P)).edges.length) :=
  codeGraph (mixedGraphCode (apexMixed P)) (mixedGraphCode_valid (apexMixed_valid h P))

theorem mixed_length :
    (mixedGraphCode (apexMixed P)).edges.length = (code Q).edges.length + (p + 1 + 1) := by
  rw [mixedGraphCode_edges_length]
  simp only [apexMixed, GraphCode.toPlanarHomMixedCode, List.length_map]
  rw [apex_length, portList_length]

/-- The apex graph on the edges `Fin (m + k)`. -/
def apexGraph : PlanarHom.MultiGraph (Fin (Q.leftVertices + Q.rightVertices + 1))
    (Fin ((code Q).edges.length + (p + 1 + 1))) where
  src e := (mixedGraph h P).src (finCongr (mixed_length P).symm e)
  dst e := (mixedGraph h P).dst (finCongr (mixed_length P).symm e)

/-- The renumbering of the edges. -/
def apexGraphEquiv : IncidenceEquiv (mixedGraph h P) (apexGraph h P) where
  vertex := Equiv.refl _
  edge := finCongr (mixed_length P)
  src_eq e := by simp [apexGraph]
  dst_eq e := by simp [apexGraph]

theorem apexGraph_src_val (e : Fin ((code Q).edges.length + (p + 1 + 1)))
    (he : e.val < (apex Q (portList P)).edges.length) :
    ((apexGraph h P).src e).val = ((apex Q (portList P)).edges[e.val]'he).1 := by
  change ((mixedGraphCode (apexMixed P)).edges.get _).1 = _
  rw [mixedGraphCode_get]
  simp only [apexMixed, GraphCode.toPlanarHomMixedCode]
  erw [List.get_eq_getElem, List.getElem_map]
  rfl

theorem apexGraph_dst_val (e : Fin ((code Q).edges.length + (p + 1 + 1)))
    (he : e.val < (apex Q (portList P)).edges.length) :
    ((apexGraph h P).dst e).val = ((apex Q (portList P)).edges[e.val]'he).2 := by
  change ((mixedGraphCode (apexMixed P)).edges.get _).2 = _
  rw [mixedGraphCode_get]
  simp only [apexMixed, GraphCode.toPlanarHomMixedCode]
  erw [List.get_eq_getElem, List.getElem_map]
  rfl

theorem apex_lt (e : Fin ((code Q).edges.length + (p + 1 + 1))) : e.val <
    (apex Q (portList P)).edges.length := by
  rw [apex_length, portList_length]; exact e.isLt

theorem hsrc (e : Fin (code Q).edges.length) :
    (apexGraph h P).src (Fin.castAdd (p + 1 + 1) e) =
        ((codeGraph (code Q) (code_valid h)).src e).castSucc := by
  apply Fin.ext
  rw [apexGraph_src_val h P _ (apex_lt P _)]
  simp only [Fin.val_castAdd, Fin.val_castSucc]
  rw [apex_get_left _ e.isLt]
  rfl

theorem hdst (e : Fin (code Q).edges.length) :
    (apexGraph h P).dst (Fin.castAdd (p + 1 + 1) e) =
        ((codeGraph (code Q) (code_valid h)).dst e).castSucc := by
  apply Fin.ext
  rw [apexGraph_dst_val h P _ (apex_lt P _)]
  simp only [Fin.val_castAdd, Fin.val_castSucc]
  rw [apex_get_left _ e.isLt]
  rfl

theorem spoke (j : Fin (p + 1 + 1)) :
    (apexGraph h P).dst (Fin.natAdd _ j) = Fin.last _ ∧ (apexGraph h P).src (Fin.natAdd _ j) ≠
        Fin.last _ := by
  constructor
  · apply Fin.ext
    rw [apexGraph_dst_val h P _ (apex_lt P _)]
    simp only [Fin.val_natAdd, Fin.val_last]
    rw [apex_get_right _ (by rw [portList_length]; exact j.isLt)]
  · intro he
    have hv := congrArg Fin.val he
    rw [apexGraph_src_val h P _ (apex_lt P _)] at hv
    simp only [Fin.val_natAdd, Fin.val_last] at hv
    rw [apex_get_right _ (by rw [portList_length]; exact j.isLt)] at hv
    have := portList_lt P _ (List.getElem_mem (by rw [portList_length]; exact j.isLt))
    simp only at hv
    omega

theorem src_spoke (i : Fin (p + 1)) :
    (apexGraph h P).src (Fin.natAdd _ i.castSucc) =
        (Fin.castAdd Q.rightVertices (P i)).castSucc := by
  apply Fin.ext
  rw [apexGraph_src_val h P _ (apex_lt P _)]
  simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_castAdd]
  rw [apex_get_right _ (by rw [portList_length]; omega)]
  exact portList_get P i _

/-- The rotation of the apex graph: the rows of the left-right planarity test. -/
def apexRows : RotationRows (apexGraph h P) :=
  (mixedRows (apexMixed_valid h P)).transport (apexGraphEquiv h P)

/-- **The rotation of the sorted graph**: the rows of the apex graph without the spokes. -/
def outRows : RotationRows (codeGraph (code Q) (code_valid h)) :=
  Apex.rows (hsrc h P) (hdst h P) (apexRows h P)

theorem apexGraph_connected (hconn : ∀ u v,
    (codeGraph (code Q) (code_valid h)).componentSetoid Finset.univ u v) :
    ∀ u v, (apexGraph h P).componentSetoid Finset.univ u v :=
  connected_of_incidenceEquiv (apexGraphEquiv h P)
    (connected_of_incidenceEquiv (mixedIncidenceEquiv (apexMixed_valid h P))
      (mixed_connected (apexMixed_valid h P) (apexMixed_support_connected h P hconn)))

theorem apexRows_euler (hconn : ∀ u v, (codeGraph (code Q) (code_valid h)).componentSetoid
    Finset.univ u v)
    (D : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (Q.toGraph h))
        (P.trans Function.Embedding.inl)) :
    (Q.leftVertices + Q.rightVertices + 1) + Fintype.card (apexRows h P).Face =
      ((code Q).edges.length + (p + 1 + 1)) + 2 := by
  have e := mixedRows_euler (apexMixed_planarValid h P D) (apexMixed_support_connected h P hconn)
    (by rw [mixed_length]; omega)
  have hc : Fintype.card (apexRows h P).Face = Fintype.card
      (mixedRows (apexMixed_valid h P)).Face := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact RotationRows.transport_face_count _ _
  rw [hc, ← mixed_length]
  exact e

end Double

end SymPlGH.Paper.Witnesses
