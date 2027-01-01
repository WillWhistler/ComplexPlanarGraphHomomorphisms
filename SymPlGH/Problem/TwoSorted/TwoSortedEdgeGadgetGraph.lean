module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionOpenCellGeometry
public import SymPlGH.Problem.Two.TwoSorted
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.PlaneDrawingSelectiveReverse
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue
public import PlanarHom.TwoTerminalInsertDegree
public import PlanarHom.PlanarStretchDegree

/-!
# Replacing a public cross-shore edge by a fixed typed strip gadget

Each host edge occurrence receives its own private vertices. Old vertices,
including isolates, retain their indices on their original shores. The new
edge list is ordered first by host occurrence and then by local occurrence.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement

noncomputable section

namespace ShoreTyped

variable {I E : Type} {G : PlanarHom.TwoTerminal I E}

/-- The private vertices of the strip gadget on the row shore. -/
abbrev RowPrivate (g : ShoreTyped G false true) :=
  {i : I // g.side (.inr i) = true}

/-- The private vertices of the strip gadget on the column shore. -/
abbrev ColumnPrivate (g : ShoreTyped G false true) :=
  {i : I // g.side (.inr i) ≠ true}

variable [Fintype I]

/-- A row endpoint is the row terminal or a numbered private row. -/
def rowPort (g : ShoreTyped G false true)
    (v : Bool ⊕ I) (hv : g.side v = true) : Option (Fin (Fintype.card g.RowPrivate)) :=
  match v with
  | .inl _ => none
  | .inr i => some (Fintype.equivFin g.RowPrivate ⟨i, hv⟩)

/-- A column endpoint is the column terminal or a numbered private column. -/
def columnPort (g : ShoreTyped G false true)
    (v : Bool ⊕ I) (hv : g.side v ≠ true) : Option (Fin (Fintype.card g.ColumnPrivate)) :=
  match v with
  | .inl _ => none
  | .inr i => some (Fintype.equivFin g.ColumnPrivate ⟨i, hv⟩)

omit [Fintype I] in
theorem dst_ne_true_of_src_true (g : ShoreTyped G false true)
    (e : E) (h : g.side (G.src e) = true) : g.side (G.dst e) ≠ true :=
  fun hd => g.edge_alternating e (h.trans hd.symm)

omit [Fintype I] in
theorem dst_true_of_src_ne_true (g : ShoreTyped G false true)
    (e : E) (h : g.side (G.src e) ≠ true) : g.side (G.dst e) = true := by
  cases hd : g.side (G.dst e)
  · cases hs : g.side (G.src e)
    · exact False.elim (g.edge_alternating e (hs.trans hd.symm))
    · exact False.elim (h hs)
  · rfl

/-- The endpoints of one physical occurrence, listed row first. -/
def edgePorts (g : ShoreTyped G false true) (e : E) :
    Option (Fin (Fintype.card g.RowPrivate)) × Option (Fin (Fintype.card g.ColumnPrivate)) :=
  if h : g.side (G.src e) = true then
    (g.rowPort (G.src e) h, g.columnPort (G.dst e) (g.dst_ne_true_of_src_true e h))
  else
    (g.rowPort (G.dst e) (g.dst_true_of_src_ne_true e h), g.columnPort (G.src e) h)

def privateEquiv (g : ShoreTyped G false true) :
    I ≃ Fin (Fintype.card g.RowPrivate) ⊕ Fin (Fintype.card g.ColumnPrivate) :=
  (Equiv.sumCompl (fun i => g.side (.inr i) = true)).symm.trans
    (Equiv.sumCongr (Fintype.equivFin g.RowPrivate) (Fintype.equivFin g.ColumnPrivate))

variable [Fintype E]

/-- Resolve a terminal or private port into the public vertex numbering. -/
def resolveEdgePort {n m p : ℕ} (terminal : Fin n) (owner : Fin m)
    (port : Option (Fin p)) : Fin (n + m * p) :=
  match port with
  | none => finSumFinEquiv (.inl terminal)
  | some i => finSumFinEquiv (.inr (finProdFinEquiv (owner, i)))

/-- The literal two shore indices of a replacement edge. -/
def replacementEdge (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) (edge : Fin host.edges.length) (localEdge : E) :
    Fin (host.leftVertices + host.edges.length * Fintype.card g.RowPrivate) ×
      Fin (host.rightVertices + host.edges.length * Fintype.card g.ColumnPrivate) :=
  (resolveEdgePort ⟨(host.edges.get edge).1, (h edge).1⟩ edge (g.edgePorts localEdge).1,
   resolveEdgePort ⟨(host.edges.get edge).2, (h edge).2⟩ edge (g.edgePorts localEdge).2)

/-- The fixed gadget is duplicated once for each host edge, and every edge
within the gadget is printed in its fixed finite enumeration. -/
def replaceGraphCode (g : ShoreTyped G false true) (host : GraphCode) (h : host.Valid) :
    GraphCode where
  leftVertices := host.leftVertices + host.edges.length * Fintype.card g.RowPrivate
  rightVertices := host.rightVertices + host.edges.length * Fintype.card g.ColumnPrivate
  edges := List.ofFn (fun i : Fin (host.edges.length * Fintype.card E) =>
    let p := finProdFinEquiv.symm i
    let endpoints := g.replacementEdge host h p.1 ((Fintype.equivFin E).symm p.2)
    (endpoints.1.val, endpoints.2.val))

/-- Replacing each edge by the gadget multiplies the number of edges by the gadget size. -/
@[simp] theorem replaceGraphCode_edges_length (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) :
    (g.replaceGraphCode host h).edges.length = host.edges.length * Fintype.card E := by
  simp [replaceGraphCode]

/-- The replaced graph code is valid. -/
theorem replaceGraphCode_valid (g : ShoreTyped G false true) (host : GraphCode) (h : host.Valid) :
    (g.replaceGraphCode host h).Valid := by
  intro idx
  rcases idx with ⟨idx, hidx⟩
  have hh : idx < host.edges.length * Fintype.card E := by
    simpa only [replaceGraphCode_edges_length] using hidx
  let p := finProdFinEquiv.symm ⟨idx, hh⟩
  let ends := g.replacementEdge host h p.1 ((Fintype.equivFin E).symm p.2)
  have hget : (g.replaceGraphCode host h).edges[ idx ] =
      (ends.1.val, ends.2.val) := by
    simp only [replaceGraphCode, List.getElem_ofFn, p, ends]
  rw [List.get_eq_getElem, hget]
  exact ⟨ends.1.isLt, ends.2.isLt⟩

/-- The numbering of the vertices of the graph with each edge replaced by the strip gadget. -/
def replacementVertexEquiv (g : ShoreTyped G false true) (host : GraphCode) :
    ((Fin host.leftVertices ⊕ Fin host.rightVertices) ⊕ (Fin host.edges.length × I)) ≃
      Fin (host.leftVertices + host.edges.length * Fintype.card g.RowPrivate) ⊕
      Fin (host.rightVertices + host.edges.length * Fintype.card g.ColumnPrivate) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) g.privateEquiv)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _)).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans
        (Equiv.sumCongr
          ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
          ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv))))

/-- Orient the host from column to row for the strip's terminal order. -/
private def hostForInsertion (host : GraphCode) (h : host.Valid) :=
  (toPlanarHomGraph (host.toGraph h)).reverse

omit [Fintype E] in
private theorem replaceVertex_row (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) (e : Fin host.edges.length)
    (v : Bool ⊕ I) (hv : g.side v = true) :
    g.replacementVertexEquiv host ((hostForInsertion host h).insertVertex e v) =
      .inl (resolveEdgePort ⟨(host.edges.get e).1, (h e).1⟩ e (g.rowPort v hv)) := by
  rcases v with (b | i)
  · cases b
    · exact False.elim (Bool.false_ne_true (g.left_side.symm.trans hv))
    · rfl
  · have hs := Equiv.sumCompl_symm_apply_of_pos
      (p := fun j : I => g.side (.inr j) = true) hv
    have hpriv : g.privateEquiv i = .inl (Fintype.equivFin g.RowPrivate ⟨i, hv⟩) := by
      rw [privateEquiv, Equiv.trans_apply, hs]
      rfl
    simp only [replacementVertexEquiv, PlanarHom.MultiGraph.insertVertex,
      Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.prodCongr_apply, Sum.map_inr,
      Prod.map_apply, Equiv.refl_apply, hpriv]
    rfl

omit [Fintype E] in
private theorem replaceVertex_column (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) (e : Fin host.edges.length)
    (v : Bool ⊕ I) (hv : g.side v ≠ true) :
    g.replacementVertexEquiv host ((hostForInsertion host h).insertVertex e v) =
      .inr (resolveEdgePort ⟨(host.edges.get e).2, (h e).2⟩ e (g.columnPort v hv)) := by
  rcases v with (b | i)
  · cases b
    · rfl
    · exact False.elim (hv g.right_side)
  · have hs := Equiv.sumCompl_symm_apply_of_neg
      (p := fun j : I => g.side (.inr j) = true) hv
    have hpriv : g.privateEquiv i = .inr (Fintype.equivFin g.ColumnPrivate ⟨i, hv⟩) := by
      rw [privateEquiv, Equiv.trans_apply, hs]
      rfl
    simp only [replacementVertexEquiv, PlanarHom.MultiGraph.insertVertex,
      Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.prodCongr_apply, Sum.map_inr,
      Prod.map_apply, Equiv.refl_apply, hpriv]
    rfl

private def orientedInsertion (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) :=
  ((hostForInsertion host h).insert G).reverseWhere (fun e => !(g.side (G.src e.2)))

/-- The host occurrence and local occurrence give the printed edge index. -/
def replacementEdgeEquiv (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) :
    (Fin host.edges.length × E) ≃ Fin (g.replaceGraphCode host h).edges.length :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin E)).trans
    (finProdFinEquiv.trans (finCongr (g.replaceGraphCode_edges_length host h).symm))

/-- Each replacement edge joins its replacement endpoints. -/
theorem replacementEdgeEquiv_get (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) (e : Fin host.edges.length) (localEdge : E) :
    (g.replaceGraphCode host h).edges.get (g.replacementEdgeEquiv host h (e, localEdge)) =
      ((g.replacementEdge host h e localEdge).1.val,
       (g.replacementEdge host h e localEdge).2.val) := by
  let f := Fintype.equivFin E
  let i := finProdFinEquiv (e, f localEdge)
  have hi : Fin.cast (g.replaceGraphCode_edges_length host h)
      (g.replacementEdgeEquiv host h (e, localEdge)) = i := rfl
  simp only [replaceGraphCode, List.get_eq_getElem, List.getElem_ofFn]
  let p := finProdFinEquiv.symm (Fin.cast (g.replaceGraphCode_edges_length host h)
    (g.replacementEdgeEquiv host h (e, localEdge)))
  change ((g.replacementEdge host h p.1 (f.symm p.2)).1.val,
    (g.replacementEdge host h p.1 (f.symm p.2)).2.val) = _
  have hp : p = (e, f localEdge) := by
    dsimp only [p]
    rw [hi]
    exact finProdFinEquiv.symm_apply_apply _
  rw [hp]
  simp only [Equiv.symm_apply_apply]

private def replacementIncidenceEquiv (g : ShoreTyped G false true)
    (host : GraphCode) (h : host.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (g.orientedInsertion host h)
      (toPlanarHomGraph ((g.replaceGraphCode host h).toGraph (g.replaceGraphCode_valid host h))) where
  vertex := g.replacementVertexEquiv host
  edge := g.replacementEdgeEquiv host h
  src_eq := by
    rintro ⟨e, f⟩
    have htgt : (toPlanarHomGraph ((g.replaceGraphCode host h).toGraph
        (g.replaceGraphCode_valid host h))).src (g.replacementEdgeEquiv host h (e, f)) =
        Sum.inl (g.replacementEdge host h e f).1 := by
      change Sum.inl _ = _
      apply congrArg Sum.inl
      apply Fin.ext
      exact congrArg Prod.fst (g.replacementEdgeEquiv_get host h e f)
    rw [htgt]
    change (Sum.inl (g.replacementEdge host h e f).1 :
        Fin (host.leftVertices + host.edges.length * Fintype.card g.RowPrivate) ⊕
          Fin (host.rightVertices + host.edges.length * Fintype.card g.ColumnPrivate)) =
      g.replacementVertexEquiv host ((g.orientedInsertion host h).src (e, f))
    apply Eq.symm
    by_cases ht : g.side (G.src f) = true
    · simpa [orientedInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        replacementEdge, edgePorts, ht] using g.replaceVertex_row host h e (G.src f) ht
    · have hf : g.side (G.src f) = false := Bool.eq_false_iff.mpr ht
      simpa [orientedInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        replacementEdge, edgePorts, ht, hf] using
        g.replaceVertex_row host h e (G.dst f) (g.dst_true_of_src_ne_true f ht)
  dst_eq := by
    rintro ⟨e, f⟩
    have htgt : (toPlanarHomGraph ((g.replaceGraphCode host h).toGraph
        (g.replaceGraphCode_valid host h))).dst (g.replacementEdgeEquiv host h (e, f)) =
        Sum.inr (g.replacementEdge host h e f).2 := by
      change Sum.inr _ = _
      apply congrArg Sum.inr
      apply Fin.ext
      exact congrArg Prod.snd (g.replacementEdgeEquiv_get host h e f)
    rw [htgt]
    change (Sum.inr (g.replacementEdge host h e f).2 :
        Fin (host.leftVertices + host.edges.length * Fintype.card g.RowPrivate) ⊕
          Fin (host.rightVertices + host.edges.length * Fintype.card g.ColumnPrivate)) =
      g.replacementVertexEquiv host ((g.orientedInsertion host h).dst (e, f))
    apply Eq.symm
    by_cases ht : g.side (G.src f) = true
    · simpa [orientedInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        replacementEdge, edgePorts, ht] using
        g.replaceVertex_column host h e (G.dst f) (g.dst_ne_true_of_src_true f ht)
    · have hf : g.side (G.src f) = false := Bool.eq_false_iff.mpr ht
      simpa [orientedInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        replacementEdge, edgePorts, ht, hf] using g.replaceVertex_column host h e (G.src f) ht

/-- The concrete replacement graph has the official plane promise. -/
theorem replaceGraphCode_plane (g : ShoreTyped G false true)
    (drawing : PlanarHom.TwoTerminal.StripDrawing G)
    (host : GraphCode) (h : host.Valid) (hp : (host.toGraph h).IsPlane) :
    ((g.replaceGraphCode host h).toGraph (g.replaceGraphCode_valid host h)).IsPlane := by
  have hh : (hostForInsertion host h).Planar := (toPlanarHomGraph_planar hp).reverse
  obtain ⟨d⟩ := hh.exists_ribbonDrawing
  have hi : (g.orientedInsertion host h).Planar :=
    (d.insert_planar drawing).reverseWhere _
  exact fromPlanarHomGraph_isPlane ((g.replacementIncidenceEquiv host h).planar_iff.mp hi)

/-- The public two-sorted plane record keeps the fixed local roster
in host occurrence order. -/
def replacePlaneInput (g : ShoreTyped G false true)
    (drawing : PlanarHom.TwoTerminal.StripDrawing G) (host : PlaneInput) : PlaneInput :=
  ⟨g.replaceGraphCode host.val (Classical.choose host.property),
    g.replaceGraphCode_valid host.val (Classical.choose host.property),
    g.replaceGraphCode_plane drawing host.val (Classical.choose host.property)
      (Classical.choose_spec host.property)⟩

end ShoreTyped

end
end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.MultiGraph

noncomputable section

namespace ShoreTyped

variable {I E : Type} {G : PlanarHom.TwoTerminal I E} [Fintype I] [Fintype E]

end ShoreTyped
end
end SymPlGH.TwoSorted
