module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramPublicInput
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGadgetGraph
public import PlanarHom.PlanarGadgetInsertion

/-!
# Same-shore substitution into a plane graph

Every old vertex is on the column shore. A copy of the supplied
two-terminal graph occupies each edge occurrence, with its own
private vertices. The output retains isolated vertices and the two
terminal incidences of a loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ShoreTyped

open PlanarCounting.Statement
open SymPlGH.Problem.GraphMatrix
open PlanarHom (TwoTerminal)
open scoped Classical

variable {I E : Type} {G : TwoTerminal I E} [Fintype I] [Fintype E]

/-- The private vertices of the gadget on the row shore. -/
abbrev PrivateRow (g : ShoreTyped G false false) :=
  {i : I // g.side (.inr i) = true}

/-- The private vertices of the gadget on the column shore. -/
abbrev PrivateColumn (g : ShoreTyped G false false) :=
  {i : I // g.side (.inr i) ≠ true}

/-- The private vertices split by shore. -/
def privateShoreEquiv (g : ShoreTyped G false false) :
    I ≃ g.PrivateRow ⊕ g.PrivateColumn :=
  (Equiv.sumCompl (fun i => g.side (.inr i) = true)).symm

/-- Row and column private indices are numbered in separate blocks,
one block per source edge. Old vertices occupy the first column block. -/
def sameShoreVertexEquiv (g : ShoreTyped G false false) (n m : ℕ) :
    Fin n ⊕ (Fin m × I) ≃
      Fin (m * Fintype.card g.PrivateRow) ⊕ Fin (n + m * Fintype.card g.PrivateColumn) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) g.privateShoreEquiv).trans
    (Equiv.prodSumDistrib _ _ _))).trans
    ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans
          (Equiv.sumCongr
            ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv)
            ((Equiv.sumCongr (Equiv.refl _)
              ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv)).trans
              finSumFinEquiv)))))

omit [Fintype E] in
/-- Old vertices are numbered on the right shore first. -/
@[simp] theorem sameShoreVertexEquiv_old (g : ShoreTyped G false false) {n m : ℕ}
    (v : Fin n) :
    g.sameShoreVertexEquiv n m (.inl v) = .inr (finSumFinEquiv (.inl v)) := rfl

omit [Fintype E] in
/-- Private row vertices are numbered on the left shore. -/
@[simp] theorem sameShoreVertexEquiv_row (g : ShoreTyped G false false) {n m : ℕ}
    (e : Fin m) (i : g.PrivateRow) :
    g.sameShoreVertexEquiv n m (.inr (e, i.val)) =
      .inl (finProdFinEquiv (e, Fintype.equivFin g.PrivateRow i)) := by
  have hp : g.privateShoreEquiv i.val = .inl i :=
    Equiv.sumCompl_symm_apply_of_pos (p := fun j : I => g.side (.inr j) = true) i.property
  simp only [sameShoreVertexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hp]
  rfl

omit [Fintype E] in
/-- Private column vertices are numbered on the right shore after the old vertices. -/
@[simp] theorem sameShoreVertexEquiv_column (g : ShoreTyped G false false) {n m : ℕ}
    (e : Fin m) (i : g.PrivateColumn) :
    g.sameShoreVertexEquiv n m (.inr (e, i.val)) =
      .inr (finSumFinEquiv (.inr (finProdFinEquiv (e, Fintype.equivFin g.PrivateColumn i)))) := by
  have hp : g.privateShoreEquiv i.val = .inr i :=
    Equiv.sumCompl_symm_apply_of_neg (p := fun j : I => g.side (.inr j) = true) i.property
  simp only [sameShoreVertexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hp]
  rfl

/-- A row endpoint must be a private vertex. A column endpoint is
either a terminal occurrence or a private vertex. -/
def sameShoreRowPort (g : ShoreTyped G false false)
    (v : Bool ⊕ I) (h : g.side v = true) : g.PrivateRow :=
  match v with
  | .inl false => False.elim (Bool.false_ne_true (g.left_side.symm.trans h))
  | .inl true => False.elim (Bool.false_ne_true (g.right_side.symm.trans h))
  | .inr i => ⟨i, h⟩

/-- The column port of a vertex of the gadget on the column shore. -/
def sameShoreColumnPort (g : ShoreTyped G false false)
    (v : Bool ⊕ I) (h : g.side v ≠ true) : Bool ⊕ g.PrivateColumn :=
  match v with
  | .inl t => .inl t
  | .inr i => .inr ⟨i, h⟩

omit [Fintype I] [Fintype E] in
theorem destination_column (g : ShoreTyped G false false) (f : E)
    (h : g.side (G.src f) = true) : g.side (G.dst f) ≠ true :=
  fun h' => g.edge_alternating f (h.trans h'.symm)

omit [Fintype I] [Fintype E] in
theorem destination_row (g : ShoreTyped G false false) (f : E)
    (h : g.side (G.src f) ≠ true) : g.side (G.dst f) = true := by
  by_contra hn
  exact g.edge_alternating f ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hn).symm)

/-- The row and column ports of an edge of the gadget. -/
def sameShorePorts (g : ShoreTyped G false false) (f : E) :
    g.PrivateRow × (Bool ⊕ g.PrivateColumn) :=
  if h : g.side (G.src f) = true then
    (g.sameShoreRowPort (G.src f) h, g.sameShoreColumnPort (G.dst f) (g.destination_column f h))
  else
    (g.sameShoreRowPort (G.dst f) (g.destination_row f h), g.sameShoreColumnPort (G.src f) h)

/-- Resolve either terminal of an ordinary source edge, keeping the
two occurrence positions even when their vertex indices coincide. -/
def sameShoreResolveColumn (g : ShoreTyped G false false) (source : Code)
    (e : Fin source.val.constraints.length) :
    Bool ⊕ g.PrivateColumn → Fin (source.val.variableCount +
      source.val.constraints.length * Fintype.card g.PrivateColumn)
  | .inl false => finSumFinEquiv (.inl (source.toPlanarHomMultiGraph.src e))
  | .inl true => finSumFinEquiv (.inl (source.toPlanarHomMultiGraph.dst e))
  | .inr i => finSumFinEquiv (.inr (finProdFinEquiv (e, Fintype.equivFin g.PrivateColumn i)))

/-- The numbered ends of the copy of a gadget edge at a constraint. -/
def sameShoreEnds (g : ShoreTyped G false false) (source : Code)
    (e : Fin source.val.constraints.length) (f : E) :
    Fin (source.val.constraints.length * Fintype.card g.PrivateRow) ×
      Fin (source.val.variableCount + source.val.constraints.length * Fintype.card g.PrivateColumn) :=
  let ports := g.sameShorePorts f
  (finProdFinEquiv (e, Fintype.equivFin g.PrivateRow ports.1),
    g.sameShoreResolveColumn source e ports.2)

/-- The numeric two-shore code lists all physical occurrences in
source-edge and then local-edge order. -/
def sameShoreGraphCode (g : ShoreTyped G false false) (source : Code) : GraphCode where
  leftVertices := source.val.constraints.length * Fintype.card g.PrivateRow
  rightVertices := source.val.variableCount +
    source.val.constraints.length * Fintype.card g.PrivateColumn
  edges := List.ofFn fun i : Fin (source.val.constraints.length * Fintype.card E) =>
    let p := finProdFinEquiv.symm i
    let ends := g.sameShoreEnds source p.1 ((Fintype.equivFin E).symm p.2)
    (ends.1.val, ends.2.val)

/-- The substituted graph has one copy of the gadget edges per constraint. -/
@[simp] theorem sameShoreGraphCode_edges_length (g : ShoreTyped G false false) (source : Code) :
    (g.sameShoreGraphCode source).edges.length =
      source.val.constraints.length * Fintype.card E := by
  simp [sameShoreGraphCode]

/-- The substituted graph code is valid. -/
theorem sameShoreGraphCode_valid (g : ShoreTyped G false false) (source : Code) :
    (g.sameShoreGraphCode source).Valid := by
  rintro ⟨i, hi⟩
  have hh : i < source.val.constraints.length * Fintype.card E := by simpa using hi
  let p := finProdFinEquiv.symm ⟨i, hh⟩
  let ends := g.sameShoreEnds source p.1 ((Fintype.equivFin E).symm p.2)
  have hget : (g.sameShoreGraphCode source).edges[i] = (ends.1.val, ends.2.val) := by
    simp only [sameShoreGraphCode, List.getElem_ofFn, p, ends]
  rw [List.get_eq_getElem, hget]
  exact ⟨ends.1.isLt, ends.2.isLt⟩

/-- The numbering of the edges of the substituted graph by its graph code. -/
def sameShoreEdgeEquiv (g : ShoreTyped G false false) (source : Code) :
    (Fin source.val.constraints.length × E) ≃ Fin (g.sameShoreGraphCode source).edges.length :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin E)).trans
    (finProdFinEquiv.trans (finCongr (g.sameShoreGraphCode_edges_length source).symm))

/-- Each edge of the same-shore substituted graph joins the same-shore ends of its source
    constraint and gadget edge. -/
theorem sameShoreEdgeEquiv_get (g : ShoreTyped G false false) (source : Code)
    (e : Fin source.val.constraints.length) (f : E) :
    (g.sameShoreGraphCode source).edges.get (g.sameShoreEdgeEquiv source (e, f)) =
      ((g.sameShoreEnds source e f).1.val, (g.sameShoreEnds source e f).2.val) := by
  let fe := Fintype.equivFin E
  let i := finProdFinEquiv (e, fe f)
  have hi : Fin.cast (g.sameShoreGraphCode_edges_length source)
      (g.sameShoreEdgeEquiv source (e, f)) = i := rfl
  simp only [sameShoreGraphCode, List.get_eq_getElem, List.getElem_ofFn]
  let p := finProdFinEquiv.symm (Fin.cast (g.sameShoreGraphCode_edges_length source)
    (g.sameShoreEdgeEquiv source (e, f)))
  change ((g.sameShoreEnds source p.1 (fe.symm p.2)).1.val,
    (g.sameShoreEnds source p.1 (fe.symm p.2)).2.val) = _
  have hp : p = (e, fe f) := by
    dsimp only [p]
    rw [hi]
    exact finProdFinEquiv.symm_apply_apply _
  rw [hp]
  simp only [Equiv.symm_apply_apply]

omit [Fintype E] in
theorem sameShoreVertex_row (g : ShoreTyped G false false) (source : Code)
    (e : Fin source.val.constraints.length) (v : Bool ⊕ I) (hv : g.side v = true) :
    g.sameShoreVertexEquiv _ _ (source.toPlanarHomMultiGraph.insertVertex e v) =
      .inl (finProdFinEquiv (e, Fintype.equivFin g.PrivateRow (g.sameShoreRowPort v hv))) := by
  rcases v with (b | i)
  · cases b
    · exact False.elim (Bool.false_ne_true (g.left_side.symm.trans hv))
    · exact False.elim (Bool.false_ne_true (g.right_side.symm.trans hv))
  · exact g.sameShoreVertexEquiv_row e ⟨i, hv⟩

omit [Fintype E] in
theorem sameShoreVertex_column (g : ShoreTyped G false false) (source : Code)
    (e : Fin source.val.constraints.length) (v : Bool ⊕ I) (hv : g.side v ≠ true) :
    g.sameShoreVertexEquiv _ _ (source.toPlanarHomMultiGraph.insertVertex e v) =
      .inr (g.sameShoreResolveColumn source e (g.sameShoreColumnPort v hv)) := by
  rcases v with (b | i)
  · cases b <;> rfl
  · exact g.sameShoreVertexEquiv_column e ⟨i, hv⟩

/-- Orient the physical occurrences from row to column for the
official rectangular block. -/
def sameShoreInsertion (g : ShoreTyped G false false) (source : Code) :=
  (source.toPlanarHomMultiGraph.insert G).reverseWhere (fun e => !(g.side (G.src e.2)))

/-- The same-shore insertion is isomorphic to the graph of its graph code. -/
def sameShoreIncidenceEquiv (g : ShoreTyped G false false) (source : Code) :
    PlanarHom.MultiGraph.IncidenceEquiv (g.sameShoreInsertion source)
      (toPlanarHomGraph ((g.sameShoreGraphCode source).toGraph (g.sameShoreGraphCode_valid source))) where
  vertex := g.sameShoreVertexEquiv _ _
  edge := g.sameShoreEdgeEquiv source
  src_eq := by
    rintro ⟨e, f⟩
    have htgt : (toPlanarHomGraph ((g.sameShoreGraphCode source).toGraph
        (g.sameShoreGraphCode_valid source))).src (g.sameShoreEdgeEquiv source (e, f)) =
        Sum.inl (g.sameShoreEnds source e f).1 := by
      change Sum.inl _ = _
      apply congrArg Sum.inl
      apply Fin.ext
      exact congrArg Prod.fst (g.sameShoreEdgeEquiv_get source e f)
    rw [htgt]
    change (Sum.inl (g.sameShoreEnds source e f).1 :
      Fin (source.val.constraints.length * Fintype.card g.PrivateRow) ⊕
      Fin (source.val.variableCount + source.val.constraints.length * Fintype.card g.PrivateColumn))
      = _
    apply Eq.symm
    by_cases ht : g.side (G.src f) = true
    · simp only [sameShoreInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        sameShoreEnds, sameShorePorts, ht, dite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      exact g.sameShoreVertex_row source e (G.src f) ht
    · have hflip : (!(g.side (G.src f))) = true := by
        rw [Bool.eq_false_iff.mpr ht, Bool.not_false]
      simp only [sameShoreInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        hflip, ite_true]
      unfold sameShoreEnds sameShorePorts
      rw [dite_eq_right ht]
      exact g.sameShoreVertex_row source e (G.dst f) (g.destination_row f ht)
  dst_eq := by
    rintro ⟨e, f⟩
    have htgt : (toPlanarHomGraph ((g.sameShoreGraphCode source).toGraph
        (g.sameShoreGraphCode_valid source))).dst (g.sameShoreEdgeEquiv source (e, f)) =
        Sum.inr (g.sameShoreEnds source e f).2 := by
      change Sum.inr _ = _
      apply congrArg Sum.inr
      apply Fin.ext
      exact congrArg Prod.snd (g.sameShoreEdgeEquiv_get source e f)
    rw [htgt]
    change (Sum.inr (g.sameShoreEnds source e f).2 :
      Fin (source.val.constraints.length * Fintype.card g.PrivateRow) ⊕
      Fin (source.val.variableCount + source.val.constraints.length * Fintype.card g.PrivateColumn))
      = _
    apply Eq.symm
    by_cases ht : g.side (G.src f) = true
    · simp only [sameShoreInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        sameShoreEnds, sameShorePorts, ht, dite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      exact g.sameShoreVertex_column source e (G.dst f) (g.destination_column f ht)
    · have hflip : (!(g.side (G.src f))) = true := by
        rw [Bool.eq_false_iff.mpr ht, Bool.not_false]
      simp only [sameShoreInsertion, PlanarHom.MultiGraph.reverseWhere, PlanarHom.MultiGraph.insert,
        hflip, ite_true]
      unfold sameShoreEnds sameShorePorts
      rw [dite_eq_right ht]
      exact g.sameShoreVertex_column source e (G.src f) ht

/-- Substitution into a planar source gives a plane graph. -/
theorem sameShoreGraphCode_plane (g : ShoreTyped G false false)
    (drawing : TwoTerminal.PlanarEdgeGadget G) (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    ((g.sameShoreGraphCode source).toGraph (g.sameShoreGraphCode_valid source)).IsPlane := by
  have hinsertion := PlanarHom.MultiGraph.Planar.insert hsource drawing
  exact fromPlanarHomGraph_isPlane
    ((g.sameShoreIncidenceEquiv source).planar_iff.mp (hinsertion.reverseWhere _))

/-- Ordinary plane inputs, including loops, become official two-shore
plane graphs. Their original vertices are all column vertices. -/
def sameShorePlaneInput (g : ShoreTyped G false false)
    (drawing : TwoTerminal.PlanarEdgeGadget G) (source : GramPlaneCode) : PlaneInput :=
  ⟨g.sameShoreGraphCode source.val, g.sameShoreGraphCode_valid source.val,
    g.sameShoreGraphCode_plane drawing source.val source.property⟩

private theorem degree_reverseWhere {V D : Type} [Fintype D]
    (M : PlanarHom.MultiGraph V D) (flip : D → Bool) (v : V) :
    (M.reverseWhere flip).degree v = M.degree v := by
  classical
  unfold PlanarHom.MultiGraph.degree
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h : flip e <;> simp [PlanarHom.MultiGraph.reverseWhere, h, Nat.add_comm]

end SymPlGH.TwoSorted.ShoreTyped
