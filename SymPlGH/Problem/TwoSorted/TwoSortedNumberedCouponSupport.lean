module

public import SymPlGH.Problem.CompletionCouponConnectors
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.IncidenceEmbedding

/-!
# Coupon support in the original graph's numbering

The original edge word is a literal prefix of the support. The two
new center vertices follow the old vertices on their respective shores.
An anchor row uses consecutive numbering with the left shore first.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.MultiGraph (IncidenceEquiv IncidenceEmbedding)
open SymPlGH.Algorithm.Pfaffian (EndpointStep)

/-- The vertices of a two-sorted graph code. -/
abbrev GraphCode.vertices (g : GraphCode) := Fin g.leftVertices ⊕ Fin g.rightVertices

/-- Decode an anchor in the original consecutive shore numbering. -/
def GraphCode.numberedAnchorVertex (g : GraphCode) (a : ℕ) (ha : a < g.leftVertices + g.rightVertices) :
    g.vertices :=
  if hl : a < g.leftVertices then .inl ⟨a, hl⟩ else .inr ⟨a - g.leftVertices, by omega⟩

/-- The numbered anchor vertex is the vertex with that number. -/
theorem GraphCode.numberedAnchorVertex_eq (g : GraphCode) (a : ℕ)
    (valid : a < g.leftVertices + g.rightVertices) :
    g.numberedAnchorVertex a valid = finSumFinEquiv.symm ⟨a, valid⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  unfold numberedAnchorVertex
  split
  · rfl
  · apply Fin.ext
    change g.leftVertices + (a - g.leftVertices) = a
    omega

/-- An anchor is joined to the center on the opposite shore. -/
def GraphCode.numberedAnchorEdge (g : GraphCode) (a : ℕ) : ℕ × ℕ :=
  if a < g.leftVertices then (a, g.rightVertices)
  else (g.leftVertices, a - g.leftVertices)

/-- The physical support: old edge occurrences, the center edge, then
one connector per supplied anchor. -/
def GraphCode.numberedCouponSupport (g : GraphCode) (anchors : List ℕ) : GraphCode where
  leftVertices := g.leftVertices + 1
  rightVertices := g.rightVertices + 1
  edges := g.edges ++ ((g.leftVertices, g.rightVertices) :: anchors.map g.numberedAnchorEdge)

/-- The literal prefix carries one unflagged occurrence per old edge.
Every center or connector edge belongs to the flagged suffix. -/
def GraphCode.numberedCouponFlags (g : GraphCode) (anchors : List ℕ) : List Bool :=
  List.replicate g.edges.length false ++ List.replicate (anchors.length + 1) true

/-- There is one coupon flag per support edge. -/
theorem GraphCode.numberedCouponFlags_length (g : GraphCode) (anchors : List ℕ) :
    (g.numberedCouponFlags anchors).length = (g.numberedCouponSupport anchors).edges.length := by
  simp [numberedCouponFlags, numberedCouponSupport]

/-- The numbered coupon support is valid. -/
theorem GraphCode.numberedCouponSupport_valid (g : GraphCode) (hg : g.Valid) (anchors : List ℕ)
    (bounds : ∀ a ∈ anchors, a < g.leftVertices + g.rightVertices) :
    (g.numberedCouponSupport anchors).Valid := by
  intro e
  have he := List.get_mem (g.numberedCouponSupport anchors).edges e
  change (g.numberedCouponSupport anchors).edges.get e ∈
    g.edges ++ ((g.leftVertices, g.rightVertices) :: anchors.map g.numberedAnchorEdge) at he
  rcases List.mem_append.mp he with hold | hnew
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hold
    change ((g.numberedCouponSupport anchors).edges.get e).1 < g.leftVertices + 1 ∧
      ((g.numberedCouponSupport anchors).edges.get e).2 < g.rightVertices + 1
    rw [← hi]
    exact ⟨Nat.lt_succ_of_lt (hg i).1, Nat.lt_succ_of_lt (hg i).2⟩
  · rcases List.mem_cons.mp hnew with hcenter | hanchor
    · change ((g.numberedCouponSupport anchors).edges.get e).1 < g.leftVertices + 1 ∧
        ((g.numberedCouponSupport anchors).edges.get e).2 < g.rightVertices + 1
      rw [hcenter]
      exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · obtain ⟨a, ha, hanchor⟩ := List.mem_map.mp hanchor
      have hb := bounds a ha
      change ((g.numberedCouponSupport anchors).edges.get e).1 < g.leftVertices + 1 ∧
        ((g.numberedCouponSupport anchors).edges.get e).2 < g.rightVertices + 1
      rw [← hanchor, GraphCode.numberedAnchorEdge]
      split <;> exact ⟨by dsimp; omega, by dsimp; omega⟩

/-- Each entry of the literal row represents exactly one original
component, and every original vertex has a representative. -/
structure NumberedCouponAnchors (g : GraphCode) (valid : g.Valid) where
  rows : List ℕ
  bounds : ∀ a ∈ rows, a < g.leftVertices + g.rightVertices
  covers : ∀ v : g.vertices, ∃! i : Fin rows.length,
    Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst) v
      (g.numberedAnchorVertex (rows.get i) (bounds _ (List.get_mem rows i)))

namespace NumberedCouponAnchors

noncomputable section

variable {g : GraphCode} {valid : g.Valid} (A : NumberedCouponAnchors g valid)

private abbrev original := toPlanarHomGraph (g.toGraph valid)

/-- The vertex of the `i`-th coupon anchor. -/
def anchor (i : Fin A.rows.length) : g.vertices :=
  g.numberedAnchorVertex (A.rows.get i) (A.bounds _ (List.get_mem A.rows i))

private def componentIndex (v : g.vertices) : Fin A.rows.length :=
  Classical.choose (A.covers v).exists

private theorem componentIndex_connection (v : g.vertices) :
    Relation.EqvGen (EndpointStep (original (g := g) (valid := valid)).src
      (original (g := g) (valid := valid)).dst) v (A.anchor (A.componentIndex v)) :=
  Classical.choose_spec (A.covers v).exists

private theorem componentIndex_congr {v w : g.vertices}
    (hw : Relation.EqvGen (EndpointStep (original (g := g) (valid := valid)).src
      (original (g := g) (valid := valid)).dst) v w) :
    A.componentIndex v = A.componentIndex w :=
  (A.covers v).unique (A.componentIndex_connection v)
    (.trans _ _ _ hw (A.componentIndex_connection w))

private theorem componentIndex_anchor (i : Fin A.rows.length) :
    A.componentIndex (A.anchor i) = i :=
  (A.covers (A.anchor i)).unique (A.componentIndex_connection (A.anchor i)) (.refl _)

private abbrev ComponentVertex (i : Fin A.rows.length) :=
  {v : g.vertices // A.componentIndex v = i}

private def edgeComponent (e : Fin g.edges.length) : Fin A.rows.length :=
  A.componentIndex ((g.toGraph valid).src e)

private abbrev ComponentEdge (i : Fin A.rows.length) :=
  {e : Fin g.edges.length // A.edgeComponent e = i}

private theorem componentIndex_endpoints (e : Fin g.edges.length) :
    A.componentIndex ((g.toGraph valid).src e) = A.componentIndex ((g.toGraph valid).dst e) :=
  A.componentIndex_congr (.rel _ _ ⟨e, rfl, rfl⟩)

private def componentGraph (i : Fin A.rows.length) :
    PlanarHom.MultiGraph (A.ComponentVertex i) (A.ComponentEdge i) where
  src e := ⟨(g.toGraph valid).src e.val, e.property⟩
  dst e := ⟨(g.toGraph valid).dst e.val, (A.componentIndex_endpoints e.val).symm.trans e.property⟩

private theorem componentGraph_planar
    (plane : (g.toGraph valid).IsPlane) (i : Fin A.rows.length) : (A.componentGraph i).Planar := by
  let iso : IncidenceEmbedding (A.componentGraph i) (original (g := g) (valid := valid)) :=
    { vertex := ⟨Subtype.val, Subtype.val_injective⟩
      edge := ⟨Subtype.val, Subtype.val_injective⟩
      src_eq := fun _ => rfl
      dst_eq := fun _ => rfl }
  exact iso.planar (toPlanarHomGraph_planar plane)

private def roots (i : Fin A.rows.length) : A.ComponentVertex i :=
  ⟨A.anchor i, A.componentIndex_anchor i⟩

private def rightShore (i : Fin A.rows.length) (v : A.ComponentVertex i) : Bool :=
  v.val.elim (fun _ => false) (fun _ => true)

private abbrev abstractSupport := completionCouponGraph A.componentGraph A.roots A.rightShore

/-- The graph code of the coupon support. -/
def supportCode : GraphCode := g.numberedCouponSupport A.rows

/-- The support code is valid. -/
theorem support_valid : A.supportCode.Valid :=
  g.numberedCouponSupport_valid valid A.rows A.bounds

private def centerVertexEquiv (left right : ℕ) :
    Bool ⊕ (Fin left ⊕ Fin right) ≃ Fin (left + 1) ⊕ Fin (right + 1) where
  toFun
    | .inl false => .inl (Fin.last left)
    | .inl true => .inr (Fin.last right)
    | .inr (.inl i) => .inl i.castSucc
    | .inr (.inr i) => .inr i.castSucc
  invFun
    | .inl i => Fin.lastCases (.inl false) (fun j => .inr (.inl j)) i
    | .inr i => Fin.lastCases (.inl true) (fun j => .inr (.inr j)) i
  left_inv := by
    rintro (center | (i | j))
    · cases center <;> simp
    · simp
    · simp
  right_inv := by
    rintro (i | j)
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

private def vertexEquiv :
    Bool ⊕ (Σ i, A.ComponentVertex i) ≃ A.supportCode.vertices :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaFiberEquiv A.componentIndex)).trans
    (centerVertexEquiv g.leftVertices g.rightVertices)

private def edgeEquiv :
    Option (Fin A.rows.length) ⊕ (Σ i, A.ComponentEdge i) ≃ Fin A.supportCode.edges.length :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaFiberEquiv A.edgeComponent)).trans <|
    (Equiv.sumComm _ _).trans <|
      (Equiv.sumCongr (Equiv.refl _) (finSuccEquiv' (0 : Fin (A.rows.length + 1))).symm).trans <|
        finSumFinEquiv.trans (finCongr (by simp [supportCode, GraphCode.numberedCouponSupport]))

private theorem edgeEquiv_old_val (i : Fin A.rows.length) (e : A.ComponentEdge i) :
    (A.edgeEquiv (.inr ⟨i, e⟩)).val = e.val.val := by
  simp [edgeEquiv]

private theorem edgeEquiv_center_val :
    (A.edgeEquiv (.inl none)).val = g.edges.length := by
  simp [edgeEquiv]

private theorem edgeEquiv_anchor_val (i : Fin A.rows.length) :
    (A.edgeEquiv (.inl (some i))).val = g.edges.length + (i.val + 1) := by
  simp [edgeEquiv, finSuccEquiv'_symm_some_above (Fin.zero_le _)]


private theorem edgeEquiv_old_get (i : Fin A.rows.length) (e : A.ComponentEdge i) :
    A.supportCode.edges.get (A.edgeEquiv (.inr ⟨i, e⟩)) = g.edges.get e.val := by
  let j := A.edgeEquiv (.inr ⟨i, e⟩)
  have hj : j.val < g.edges.length := by
    simpa only [j, A.edgeEquiv_old_val] using e.val.isLt
  have hj' : j.val <
      (g.edges ++ ((g.leftVertices, g.rightVertices) :: A.rows.map g.numberedAnchorEdge)).length :=
    j.isLt
  change (g.edges ++ ((g.leftVertices, g.rightVertices) :: A.rows.map g.numberedAnchorEdge))[j.val]'hj' = g.edges[e.val.val]
  rw [List.getElem_append_left hj]
  simp only [j, A.edgeEquiv_old_val]
  rfl

private theorem edgeEquiv_center_get :
    A.supportCode.edges.get (A.edgeEquiv (.inl none)) = (g.leftVertices, g.rightVertices) := by
  let j := A.edgeEquiv (.inl none)
  have hj : g.edges.length ≤ j.val := by simp [j, A.edgeEquiv_center_val]
  have hj' : j.val <
      (g.edges ++ ((g.leftVertices, g.rightVertices) :: A.rows.map g.numberedAnchorEdge)).length :=
    j.isLt
  change (g.edges ++ ((g.leftVertices, g.rightVertices) :: A.rows.map g.numberedAnchorEdge))[j.val]'hj' = (g.leftVertices, g.rightVertices)
  rw [List.getElem_append_right hj]
  simp [j, A.edgeEquiv_center_val]

private theorem edgeEquiv_anchor_get (i : Fin A.rows.length) :
    A.supportCode.edges.get (A.edgeEquiv (.inl (some i))) = g.numberedAnchorEdge (A.rows.get i) := by
  let j := A.edgeEquiv (.inl (some i))
  have hval : j.val = g.edges.length + (i.val + 1) := A.edgeEquiv_anchor_val i
  have hj : g.edges.length ≤ j.val := by omega
  have hj' : j.val <
      (g.edges ++ ((g.leftVertices, g.rightVertices) :: A.rows.map g.numberedAnchorEdge)).length :=
    j.isLt
  change (g.edges ++ ((g.leftVertices, g.rightVertices) :: A.rows.map g.numberedAnchorEdge))[j.val]'hj' = g.numberedAnchorEdge A.rows[i.val]
  rw [List.getElem_append_right hj]
  simp [hval]

private def supportIncidenceEquiv : IncidenceEquiv A.abstractSupport
    (toPlanarHomGraph (A.supportCode.toGraph A.support_valid)) where
  vertex := A.vertexEquiv
  edge := A.edgeEquiv
  src_eq := by
    rintro ((_|i) | ⟨i,e⟩)
    · apply congrArg Sum.inl
      exact Fin.ext (congrArg Prod.fst A.edgeEquiv_center_get)
    · by_cases hleft : A.rows[i.val] < g.leftVertices
      · have h := congrArg Prod.fst (A.edgeEquiv_anchor_get i)
        simp only [GraphCode.numberedAnchorEdge, List.get_eq_getElem, ite_eq_left hleft] at h
        have hv : A.vertexEquiv (A.abstractSupport.src (.inl (some i))) =
            Sum.inl (Fin.castSucc ⟨A.rows.get i, hleft⟩) := by
          simp [abstractSupport, completionCouponGraph, rightShore, roots, anchor,
            GraphCode.numberedAnchorVertex, hleft, vertexEquiv, centerVertexEquiv]
          rfl
        rw [hv]
        exact congrArg Sum.inl (Fin.ext h)
      · have h := congrArg Prod.fst (A.edgeEquiv_anchor_get i)
        simp only [GraphCode.numberedAnchorEdge, List.get_eq_getElem, ite_eq_right hleft] at h
        have hv : A.vertexEquiv (A.abstractSupport.src (.inl (some i))) =
            Sum.inl (Fin.last g.leftVertices) := by
          simp [abstractSupport, completionCouponGraph, rightShore, roots, anchor,
            GraphCode.numberedAnchorVertex, hleft, vertexEquiv, centerVertexEquiv]
          rfl
        rw [hv]
        exact congrArg Sum.inl (Fin.ext h)
    · apply congrArg Sum.inl
      exact Fin.ext (congrArg Prod.fst (A.edgeEquiv_old_get i e))
  dst_eq := by
    rintro ((_|i) | ⟨i,e⟩)
    · apply congrArg Sum.inr
      exact Fin.ext (congrArg Prod.snd A.edgeEquiv_center_get)
    · by_cases hleft : A.rows[i.val] < g.leftVertices
      · have h := congrArg Prod.snd (A.edgeEquiv_anchor_get i)
        simp only [GraphCode.numberedAnchorEdge, List.get_eq_getElem, ite_eq_left hleft] at h
        have hv : A.vertexEquiv (A.abstractSupport.dst (.inl (some i))) =
            Sum.inr (Fin.last g.rightVertices) := by
          simp [abstractSupport, completionCouponGraph, rightShore, roots, anchor,
            GraphCode.numberedAnchorVertex, hleft, vertexEquiv, centerVertexEquiv]
          rfl
        rw [hv]
        exact congrArg Sum.inr (Fin.ext h)
      · have h := congrArg Prod.snd (A.edgeEquiv_anchor_get i)
        simp only [GraphCode.numberedAnchorEdge, List.get_eq_getElem, ite_eq_right hleft] at h
        have hbound : A.rows[i.val] < g.leftVertices + g.rightVertices :=
          A.bounds _ (List.get_mem A.rows i)
        have hr : A.rows[i.val] - g.leftVertices < g.rightVertices := by omega
        have hv : A.vertexEquiv (A.abstractSupport.dst (.inl (some i))) =
            Sum.inr (Fin.castSucc ⟨A.rows.get i - g.leftVertices, hr⟩) := by
          simp [abstractSupport, completionCouponGraph, rightShore, roots, anchor,
            GraphCode.numberedAnchorVertex, hleft, vertexEquiv, centerVertexEquiv]
          rfl
        rw [hv]
        exact congrArg Sum.inr (Fin.ext h)
    · apply congrArg Sum.inr
      exact Fin.ext (congrArg Prod.snd (A.edgeEquiv_old_get i e))

/-- The drawing is transported to the original prefix and the listed
center/anchor suffix by an incidence equivalence on actual occurrences. -/
theorem support_plane (plane : (g.toGraph valid).IsPlane) :
    (A.supportCode.toGraph A.support_valid).IsPlane := by
  classical
  exact fromPlanarHomGraph_isPlane (A.supportIncidenceEquiv.planar_iff.mp
    (completionCouponGraph_planar A.componentGraph (A.componentGraph_planar plane) A.roots A.rightShore))

/-- The coupon support as a plane input. -/
def supportPlaneInput (plane : (g.toGraph valid).IsPlane) : PlaneInput :=
  ⟨A.supportCode, ⟨A.support_valid, A.support_plane plane⟩⟩

private theorem componentConnection_lift (i : Fin A.rows.length)
    {v w : g.vertices}
    (hvw : Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst) v w)
    (hv : A.componentIndex v = i) (hw : A.componentIndex w = i) :
    Relation.EqvGen (EndpointStep (A.componentGraph i).src (A.componentGraph i).dst)
      ⟨v, hv⟩ ⟨w, hw⟩ := by
  induction hvw with
  | rel v w step =>
    obtain ⟨e, rfl, rfl⟩ := step
    exact .rel _ _ ⟨⟨e, hv⟩, rfl, rfl⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ (ih hw hv)
  | trans v w z hvw _ ih₁ ih₂ =>
    have hw := (A.componentIndex_congr hvw).symm.trans hv
    exact .trans _ _ _ (ih₁ hv hw) (ih₂ hw ‹A.componentIndex z = i›)

private theorem componentConnection (i : Fin A.rows.length) (v : A.ComponentVertex i) :
    Relation.EqvGen (EndpointStep (A.componentGraph i).src (A.componentGraph i).dst)
      v (A.roots i) := by
  have h := A.componentIndex_connection v.val
  rw [v.property] at h
  exact A.componentConnection_lift i h v.property (A.componentIndex_anchor i)

private theorem lift_abstract_connection
    {v w : Bool ⊕ (Σ i, A.ComponentVertex i)}
    (hvw : Relation.EqvGen (EndpointStep A.abstractSupport.src A.abstractSupport.dst) v w) :
    Relation.EqvGen
      (EndpointStep (A.supportCode.toGraph A.support_valid).src
        (A.supportCode.toGraph A.support_valid).dst)
      (A.vertexEquiv v) (A.vertexEquiv w) := by
  induction hvw with
  | rel v w step =>
    obtain ⟨e, hs, ht⟩ := step
    exact .rel _ _ ⟨A.edgeEquiv e, (A.supportIncidenceEquiv.src_eq e).trans (congrArg _ hs),
      (A.supportIncidenceEquiv.dst_eq e).trans (congrArg _ ht)⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Every numbered support vertex is connected to the fresh left
center. In particular, a singleton original component gets a connector. -/
theorem support_connected (v : A.supportCode.vertices) :
    Relation.EqvGen
      (EndpointStep (A.supportCode.toGraph A.support_valid).src
        (A.supportCode.toGraph A.support_valid).dst)
      v (.inl (Fin.last g.leftVertices)) := by
  obtain ⟨w, rfl⟩ := A.vertexEquiv.surjective v
  exact A.lift_abstract_connection
    (completionCouponGraph_connectedToCenter A.componentGraph A.roots A.rightShore
      A.componentConnection w)


/-- Retain all old occurrences once, and flag the appended connectors. -/
def flaggedSupport (plane : (g.toGraph valid).IsPlane) : FlaggedPlaneInput :=
  ⟨(A.supportPlaneInput plane, g.numberedCouponFlags A.rows), g.numberedCouponFlags_length A.rows⟩

/-- The flagged support has the numbered coupon support as graph. -/
@[simp] theorem flaggedSupport_graph (plane : (g.toGraph valid).IsPlane) :
    (A.flaggedSupport plane).val.1.val = g.numberedCouponSupport A.rows := rfl

/-- The flagged support carries the numbered coupon flags. -/
@[simp] theorem flaggedSupport_flags (plane : (g.toGraph valid).IsPlane) :
    (A.flaggedSupport plane).val.2 = g.numberedCouponFlags A.rows := rfl

/-- For a plane graph, the flagged coupon support is connected. -/
theorem flaggedSupport_connected (plane : (g.toGraph valid).IsPlane) :
    let input := (A.flaggedSupport plane).val.1
    let graph := input.val.toGraph (Classical.choose input.property)
    ∃ root : input.val.vertices,
      ∀ vertex, Relation.EqvGen (EndpointStep graph.src graph.dst) vertex root :=
  ⟨.inl (Fin.last g.leftVertices), A.support_connected⟩


private theorem zipWith_replicate_same_length
    {X Y Z : Type*} (f : X → Y → Z) (items : List X) (mark : Y) :
    items.zipWith f (List.replicate items.length mark) = items.map (fun it => f it mark) := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp [List.replicate_succ, ih]

/-- Deleting the flagged suffix recovers the original edge word on
the padded shores. The two center vertices remain as isolates. -/
theorem flaggedSupport_projection_edges (plane : (g.toGraph valid).IsPlane) :
    ((A.flaggedSupport plane).replicateEdges 1 0).val.edges = g.edges := by
  let suffix := (g.leftVertices, g.rightVertices) :: A.rows.map g.numberedAnchorEdge
  let marks := g.numberedCouponFlags A.rows
  let blocks (edge : ℕ × ℕ) (flag : Bool) := List.replicate (if flag then 0 else 1) edge
  have hlen : marks.length = (g.edges ++ suffix).length := g.numberedCouponFlags_length A.rows
  have hzip :
      (List.ofFn fun i : Fin (g.edges ++ suffix).length =>
        blocks ((g.edges ++ suffix).get i) (marks.get (Fin.cast hlen.symm i))) =
        (g.edges ++ suffix).zipWith blocks marks := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_zipWith, hlen, min_self]
    · intro i hi hj
      rw [List.getElem_ofFn, List.getElem_zipWith]
      rfl
  change (List.ofFn (fun i : Fin (g.edges ++ suffix).length =>
    blocks ((g.edges ++ suffix).get i) (marks.get (Fin.cast hlen.symm i)))).flatten =
      g.edges
  rw [hzip]
  have hmarks : marks = List.replicate g.edges.length false ++ List.replicate suffix.length true := by
    simp [marks, suffix, GraphCode.numberedCouponFlags]
  rw [hmarks, List.zipWith_append (by simp), List.flatten_append,
    zipWith_replicate_same_length, zipWith_replicate_same_length]
  simp only [blocks, Bool.false_eq_true, ite_false, List.replicate_one, ite_true,
    List.replicate_zero, List.flatten_eq_flatMap, List.flatMap_map, id_eq,
    List.flatMap_singleton']
  have hempty : suffix.flatMap (fun _ => ([] : List (ℕ × ℕ))) = [] := by
    induction suffix with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hempty, List.append_nil]

/-- After removing coupon occurrences the original graph remains, with
one isolated center on each shore. -/
theorem flaggedSupport_projection (plane : (g.toGraph valid).IsPlane) :
    ((A.flaggedSupport plane).replicateEdges 1 0).val =
      ⟨g.leftVertices + 1, g.rightVertices + 1, g.edges⟩ := by
  exact congrArg (GraphCode.mk (g.leftVertices + 1) (g.rightVertices + 1))
    (A.flaggedSupport_projection_edges plane)

end
end NumberedCouponAnchors
end SymPlGH.TwoSorted
