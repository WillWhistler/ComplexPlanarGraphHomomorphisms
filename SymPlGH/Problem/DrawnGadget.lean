module

public import SymPlGH.Problem.CableBaseBalance
public import SymPlGH.Problem.Ordered.OrderedBoundaryBarePort
public import SymPlGH.Problem.Ordered.OrderedTernaryZeroPin
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives
public import SymPlGH.Problem.BoundaryArrayWitness
public import SymPlGH.Problem.Ordered.OrderedBoundaryLoop

@[expose] public section

attribute [local simp] Function.swap

/-!
# Drawn gadgets built by ordered boundary operations

A drawn gadget with `n` ordered ports is a graph with an ordered-boundary
drawing and labels (`Gadget`). It is built from a single boundary edge by
adding an edge between consecutive ports (`adj`), a loop at a port (`loop`),
a bare first port (`bare`), a cyclic rotation of the ports (`rot`) and the
summation of the first port into the interior (`sum0`). Every operation keeps
the graph explicit, so its boundary value (`Gadget.value`), its connectivity
(`Gadget.Linked`: every vertex joined to the first port) and its undirected
tallies (`Gadget.Tallied`) are computed operation by operation.
-/

noncomputable section

namespace SymPlGH.Drawn

open PlanarHom PlanarHom.MultiGraph PlanarHom.Fisher SymPlGH.HolantNetwork SymPlGH.Cable
open scoped Classical BigOperators

/-- **A drawn gadget** with `n` ordered ports and labels in `Fin b`. -/
structure Gadget (b n : ℕ) where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  graph : MultiGraph (Fin n ⊕ V) E
  drawing : OrderedBoundaryDrawing graph
  kind : E → Fin b

attribute [instance] Gadget.fV Gadget.fE

variable {b : ℕ}

/-- A single edge between two ports. -/
abbrev edge (k : Fin b) : Gadget b 2 := ⟨Empty, Unit, boundaryEdgeGraph, boundaryEdgeOrderedDrawing, fun _ => k⟩

/-- An edge between the consecutive ports `i` and `i + 1`. -/
abbrev adj {n : ℕ} (g : Gadget b n) (i : Fin (n - 1)) (k : Fin b) : Gadget b n :=
  ⟨g.V, g.E ⊕ Unit, g.graph.withEdge (.inl (pathSource i)) (.inl (pathTarget i)), g.drawing.addAdjacentEdge i,
    Sum.elim g.kind fun _ => k⟩

/-- A loop at a port. -/
abbrev loop {n : ℕ} (g : Gadget b n) (j : Fin n) (k : Fin b) : Gadget b n :=
  ⟨g.V, g.E ⊕ Unit, g.graph.withEdge (.inl j) (.inl j), Classical.choice (g.drawing.exists_addBoundaryLoop j),
    Sum.elim g.kind fun _ => k⟩

/-- A new bare first port. -/
abbrev bare {n : ℕ} (g : Gadget b (n + 1)) : Gadget b (n + 2) :=
  ⟨g.V, g.E, prependBarePortGraph g.graph, g.drawing.prependBarePort, g.kind⟩

/-- The last port moved to the front. -/
abbrev rot {n : ℕ} (g : Gadget b (n + 2)) : Gadget b (n + 2) :=
  ⟨g.V, g.E, cyclicBoundaryGraph g.graph, g.drawing.rotateCut, g.kind⟩

/-- The first port summed into the interior. -/
abbrev sum0 {n : ℕ} (g : Gadget b (n + 2)) : Gadget b (n + 1) :=
  ⟨Unit ⊕ g.V, g.E, hideFirstPortGraph g.graph, g.drawing.hideFirstPort, g.kind⟩

section Value

variable {C K : Type} [Fintype C] [Field K] (M : Fin b → Matrix C C K)

/-- The boundary value of a gadget. -/
def Gadget.value {n : ℕ} (g : Gadget b n) (pins : Fin n → C) : K :=
  boundaryGraphValue g.graph (fun e => M (g.kind e)) (fun _ => 1) pins

/-- The value of a single edge gadget is the matrix entry of its endpoints. -/
theorem edge_value (k : Fin b) (x : Fin 2 → C) : (edge k).value M x = M k (x 0) (x 1) :=
  boundaryGraphValue_boundaryEdge (M k) x

/-- Adding an edge with label `k` between the path neighbours `i` and `i + 1` multiplies the gadget
    value by the entry of `M k` at those two boundary values. -/
theorem adj_value {n : ℕ} (g : Gadget b n) (i : Fin (n - 1)) (k : Fin b) (x : Fin n → C) :
    (adj g i k).value M x = g.value M x * M k (x (pathSource i)) (x (pathTarget i)) := by
  have h : (fun e => M ((adj g i k).kind e)) = Sum.elim (fun e => M (g.kind e)) (fun _ => M k) := by
    funext e; rcases e <;> rfl
  unfold Gadget.value
  rw [h]
  exact boundaryGraphValue_addAdjacentEdge g.graph _ (M k) i _ x

/-- Adding a loop of colour `k` at port `j` multiplies the gadget value by `M k (x j) (x j)`. -/
theorem loop_value {n : ℕ} (g : Gadget b n) (j : Fin n) (k : Fin b) (x : Fin n → C) :
    (loop g j k).value M x = g.value M x * M k (x j) (x j) := by
  have h : (fun e => M ((loop g j k).kind e)) = Sum.elim (fun e => M (g.kind e)) (fun _ => M k) := by
    funext e; rcases e <;> rfl
  unfold Gadget.value
  rw [h]
  exact boundaryGraphValue_addLoop g.graph _ (M k) j _ x

/-- Adding a bare boundary point in front gives the value of the old gadget at the remaining
    boundary points. -/
theorem bare_value {n : ℕ} (g : Gadget b (n + 1)) (x : Fin (n + 2) → C) :
    (bare g).value M x = g.value M (x ∘ Fin.succ) :=
  boundaryGraphValue_prependBarePort g.graph _ x

/-- The value of a rotated gadget is the value at the rotated boundary. -/
theorem rot_value {n : ℕ} (g : Gadget b (n + 2)) (x : Fin (n + 2) → C) :
    (rot g).value M x = g.value M (x ∘ finRotate (n + 2)) :=
  boundaryGraphValue_reindex_ports g.graph (finRotate (n + 2)) _ _ x

/-- Summing out the first boundary point gives the sum over `r` of the old value with `r` at that
    point. -/
theorem sum0_value {n : ℕ} (g : Gadget b (n + 2)) (x : Fin (n + 1) → C) :
    (sum0 g).value M x = ∑ r : C, g.value M (Fin.cons r x) := by
  show boundaryGraphValue (hideFirstPortGraph g.graph) (fun e => M (g.kind e)) (fun _ => 1) x =
    ∑ r : C, boundaryGraphValue g.graph (fun e => M (g.kind e)) (fun _ => 1) (Fin.cons r x)
  let _ : DecidableEq Unit := Classical.decEq _
  have read (root : Unit → C) (colour : g.V → C) (v : Fin (n + 2) ⊕ g.V) :
      Sum.elim x (Sum.elim root colour) (hideFirstPortIndex v) =
        Sum.elim (Fin.cons (root ()) x) colour v := by
    rcases v with i | v
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl
  simp only [boundaryGraphValue, Finset.prod_const_one, one_mul, PlanarHom.TwoTerminal.sum_colorings_sum]
  apply Fintype.sum_equiv (Equiv.funUnique Unit C)
  intro root
  refine Finset.sum_congr (by ext colour; simp) (fun colour _ => ?_)
  simp only [hideFirstPortGraph, MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply, read]
  rfl

end Value

/-! ### Connectivity -/

section Linked

/-- Every vertex is joined to the first port. -/
def Linked {n : ℕ} (g : Gadget b (n + 1)) : Prop := ∀ x, Conn g.graph x (.inl 0)

/-- Adding an edge preserves connectivity. -/
theorem conn_withEdge {V E : Type} {G : MultiGraph V E} (u v : V) {a c : V} (h : Conn G a c) :
    Conn (G.withEdge u v) a c :=
  Conn.map id (fun e => ⟨.inl e, rfl, rfl⟩) h

/-- A single edge gadget is linked. -/
theorem edge_linked (k : Fin b) : Linked (edge k) := by
  rintro (i | z)
  · fin_cases i
    · exact Relation.EqvGen.refl _
    · exact (Conn.edge boundaryEdgeGraph ()).symm'
  · exact z.elim

/-- Adding an adjacent edge keeps a gadget linked. -/
theorem adj_linked {n : ℕ} (g : Gadget b (n + 1)) (i : Fin (n + 1 - 1)) (k : Fin b) (h : Linked g) :
    Linked (adj g i k) := fun x => conn_withEdge _ _ (h x)

/-- The loop gadget is linked. -/
theorem loop_linked {n : ℕ} (g : Gadget b (n + 1)) (j : Fin (n + 1)) (k : Fin b) (h : Linked g) :
    Linked (loop g j k) := fun x => conn_withEdge _ _ (h x)

/-- A bare port joined at once to its neighbour. -/
theorem bare_adj_linked {n : ℕ} (g : Gadget b (n + 1)) (k : Fin b) (h : Linked g) :
    Linked (adj (bare g) ⟨0, by omega⟩ k) := by
  have new : Conn (adj (bare g) ⟨0, by omega⟩ k).graph (.inl 0) (.inl 1) :=
    Conn.edge (adj (bare g) ⟨0, by omega⟩ k).graph (.inr ())
  have old : ∀ y : Fin (n + 1) ⊕ g.V, Conn (adj (bare g) ⟨0, by omega⟩ k).graph (Sum.map Fin.succ id y) (.inl 1) := by
    intro y
    have := Conn.map (H := (adj (bare g) ⟨0, by omega⟩ k).graph) (Sum.map Fin.succ id)
      (fun e => ⟨.inl e, rfl, rfl⟩) (h y)
    exact this
  rintro (i | v)
  · refine Fin.cases (Relation.EqvGen.refl _) (fun i => (old (.inl i)).trans' new.symm') i
  · exact (old (.inr v)).trans' new.symm'

/-- Rotation keeps a gadget linked. -/
theorem rot_linked {n : ℕ} (g : Gadget b (n + 2)) (h : Linked g) : Linked (rot g) := by
  let vtx : Fin (n + 2) ⊕ g.V ≃ Fin (n + 2) ⊕ g.V := (finRotate (n + 2)).sumCongr (Equiv.refl _)
  have tr : ∀ y, Conn (rot g).graph (vtx y) (vtx (.inl 0)) := fun y => Conn.reindex vtx (Equiv.refl _) (h y)
  have last : vtx (.inl (Fin.last (n + 1))) = .inl 0 := by simp [vtx]
  intro x
  have hx : vtx (vtx.symm x) = x := vtx.apply_symm_apply x
  rw [← hx]
  exact (tr _).trans' ((tr (.inl (Fin.last (n + 1)))).symm'.trans' (by rw [last]; exact Relation.EqvGen.refl _))

/-- Summing out the first boundary point keeps a gadget linked. -/
theorem sum0_linked {n : ℕ} (g : Gadget b (n + 2)) (h : Linked g) : Linked (sum0 g) := by
  have tr : ∀ y, Conn (sum0 g).graph (hideFirstPortIndex y) (hideFirstPortIndex (.inl 0)) :=
    fun y => Conn.reindex hideFirstPortIndex (Equiv.refl _) (h y)
  have one : hideFirstPortIndex (.inl (1 : Fin (n + 2)) : Fin (n + 2) ⊕ g.V) = .inl 0 := rfl
  intro x
  have hx : hideFirstPortIndex (hideFirstPortIndex.symm x) = x := hideFirstPortIndex.apply_symm_apply x
  rw [← hx]
  exact (tr _).trans' ((tr (.inl 1)).symm'.trans' (by rw [one]; exact Relation.EqvGen.refl _))

/-- A linked gadget joins its ports. -/
theorem drawingConn_of_linked {n : ℕ} (g : Gadget b (n + 1)) (h : Linked g) : DrawingConn g.graph :=
  ⟨fun v => ⟨0, h (.inr v)⟩, fun _ => (h _).trans' (h _).symm'⟩

end Linked

/-! ### Tallies -/

section Tallied

/-- Private vertices have tally zero and the ports tally `t`. -/
def Tallied {n : ℕ} (g : Gadget b n) (charge : Fin b → ℤ) (t : Fin n → ℤ) : Prop :=
  (∀ v, graphTally g.graph (fun e => charge (g.kind e)) (.inr v) = 0) ∧
    ∀ p, graphTally g.graph (fun e => charge (g.kind e)) (.inl p) = t p

variable (charge : Fin b → ℤ)

/-- A tally respects equality of tallies. -/
theorem Tallied.congr {n : ℕ} {g : Gadget b n} {t t' : Fin n → ℤ} (h : Tallied g charge t) (ht : t = t') :
    Tallied g charge t' := ht ▸ h

/-- Adding an edge adds its charge at each endpoint to the graph tally. -/
theorem graphTally_withEdge {V E : Type} [Fintype E] (G : MultiGraph V E) (kind : E → Fin b) (k : Fin b)
    (u v x : V) :
    graphTally (G.withEdge u v) (fun e => charge (Sum.elim kind (fun _ => k) e)) x =
      graphTally G (fun e => charge (kind e)) x + ((if u = x then charge k else 0) + (if v = x then charge k else 0)) := by
  unfold graphTally
  rw [Fintype.sum_sum_type]
  simp only [MultiGraph.withEdge, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- A single edge gadget is tallied by its edge charge. -/
theorem edge_tallied (k : Fin b) : Tallied (edge k) charge (fun _ => charge k) := by
  refine ⟨fun v => v.elim, fun p => ?_⟩
  unfold graphTally
  fin_cases p <;> simp [boundaryEdgeGraph]

/-- Adding an adjacent edge updates the tally. -/
theorem adj_tallied {n : ℕ} (g : Gadget b n) (i : Fin (n - 1)) (k : Fin b) {t : Fin n → ℤ}
    (h : Tallied g charge t) :
    Tallied (adj g i k) charge (fun p => t p + ((if pathSource i = p then charge k else 0) +
      (if pathTarget i = p then charge k else 0))) := by
  refine ⟨fun v => ?_, fun p => ?_⟩
  · exact (graphTally_withEdge charge g.graph g.kind k _ _ (.inr v)).trans (by rw [h.1 v]; simp)
  · exact (graphTally_withEdge charge g.graph g.kind k _ _ (.inl p)).trans (by rw [h.2 p]; simp)

/-- Adding a loop of kind `k` at boundary point `j` adds twice the charge of `k` to the tally at
    `j`. -/
theorem loop_tallied {n : ℕ} (g : Gadget b n) (j : Fin n) (k : Fin b) {t : Fin n → ℤ}
    (h : Tallied g charge t) :
    Tallied (loop g j k) charge (fun p => t p + ((if j = p then charge k else 0) + (if j = p then charge k else 0))) := by
  refine ⟨fun v => ?_, fun p => ?_⟩
  · exact (graphTally_withEdge charge g.graph g.kind k _ _ (.inr v)).trans (by rw [h.1 v]; simp)
  · exact (graphTally_withEdge charge g.graph g.kind k _ _ (.inl p)).trans (by rw [h.2 p]; simp)

/-- Prepending a bare port shifts the source vertices. -/
theorem bare_src {n : ℕ} {V E : Type} (G : MultiGraph (Fin (n + 1) ⊕ V) E) (e : E) :
    (prependBarePortGraph G).src e = Sum.map Fin.succ id (G.src e) := rfl

/-- Prepending a bare port shifts the target vertices. -/
theorem bare_dst {n : ℕ} {V E : Type} (G : MultiGraph (Fin (n + 1) ⊕ V) E) (e : E) :
    (prependBarePortGraph G).dst e = Sum.map Fin.succ id (G.dst e) := rfl

/-- Adding a bare boundary point gives tally zero at the new point. -/
theorem bare_tallied {n : ℕ} (g : Gadget b (n + 1)) {t : Fin (n + 1) → ℤ} (h : Tallied g charge t) :
    Tallied (bare g) charge (Fin.cons 0 t) := by
  have shift : ∀ y : Fin (n + 1) ⊕ g.V,
      graphTally (bare g).graph (fun e => charge ((bare g).kind e)) (Sum.map Fin.succ id y) =
        graphTally g.graph (fun e => charge (g.kind e)) y := by
    intro y
    unfold graphTally
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have inj : Function.Injective (Sum.map Fin.succ id : Fin (n + 1) ⊕ g.V → Fin (n + 2) ⊕ g.V) :=
      Sum.map_injective.mpr ⟨Fin.succ_injective _, Function.injective_id⟩
    simp only [bare_src, bare_dst, inj.eq_iff]
  refine ⟨fun v => (shift (.inr v)).trans (h.1 v), fun p => ?_⟩
  refine Fin.cases ?_ (fun i => (shift (.inl i)).trans (h.2 i)) p
  unfold graphTally
  apply Finset.sum_eq_zero
  intro e _
  have ne0 : ∀ z : Fin (n + 1) ⊕ g.V, Sum.map Fin.succ id z ≠ Sum.inl (0 : Fin (n + 2)) := by
    rintro (i | v) h
    · exact Fin.succ_ne_zero i (Sum.inl_injective h)
    · exact Sum.inr_ne_inl h
  simp only [bare_src, bare_dst, ne0, ite_false, add_zero]

/-- Rotating a gadget rotates its tally. -/
theorem rot_tallied {n : ℕ} (g : Gadget b (n + 2)) {t : Fin (n + 2) → ℤ} (h : Tallied g charge t) :
    Tallied (rot g) charge (t ∘ (finRotate (n + 2)).symm) := by
  let vtx : Fin (n + 2) ⊕ g.V ≃ Fin (n + 2) ⊕ g.V := (finRotate (n + 2)).sumCongr (Equiv.refl _)
  have tr : ∀ y, graphTally (rot g).graph (fun e => charge ((rot g).kind e)) (vtx y) =
      graphTally g.graph (fun e => charge (g.kind e)) y :=
    fun y => graphTally_reindex g.graph (fun e => charge (g.kind e)) vtx (Equiv.refl _) y
  refine ⟨fun v => (tr (.inr v)).trans (h.1 v), fun p => ?_⟩
  have := tr (.inl ((finRotate (n + 2)).symm p))
  simp only [vtx, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply] at this
  exact this.trans (h.2 _)

/-- Rotating a gadget gives any tally equal to the rotated tally. -/
theorem rot_tallied' {n : ℕ} (g : Gadget b (n + 2)) {t t' : Fin (n + 2) → ℤ} (h : Tallied g charge t)
    (ht : ∀ j, t' (finRotate (n + 2) j) = t j) : Tallied (rot g) charge t' := by
  refine (rot_tallied charge g h).congr charge ?_
  funext p
  have := ht ((finRotate (n + 2)).symm p)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- Summing out a boundary point of tally zero keeps the tally on the remaining points. -/
theorem sum0_tallied {n : ℕ} (g : Gadget b (n + 2)) {t : Fin (n + 2) → ℤ} (h : Tallied g charge t)
    (h0 : t 0 = 0) : Tallied (sum0 g) charge (t ∘ Fin.succ) := by
  have tr : ∀ y, graphTally (sum0 g).graph (fun e => charge ((sum0 g).kind e)) (hideFirstPortIndex y) =
      graphTally g.graph (fun e => charge (g.kind e)) y :=
    fun y => graphTally_reindex g.graph (fun e => charge (g.kind e)) hideFirstPortIndex (Equiv.refl _) y
  refine ⟨fun v => ?_, fun p => (tr (.inl p.succ)).trans (h.2 _)⟩
  rcases v with u | v
  · exact (tr (.inl 0)).trans ((h.2 0).trans h0)
  · exact (tr (.inr v)).trans (h.1 v)

end Tallied

end SymPlGH.Drawn
