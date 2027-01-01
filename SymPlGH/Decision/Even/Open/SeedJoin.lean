module

public import SymPlGH.Problem.TwoSorted.TwoSortedBoundaryDrawingBridge
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock

/-!
# A gadget joined at its two ports

Theorem 42.1 with Lemma 14.21: the two ports of a gadget lie on the boundary axis of its ordered drawing, so
one more edge between them, drawn along the axis, keeps the graph plane. The
code of the gadget joined at its ports (`joinCode`) is its ordinary code with that edge last, and it is plane
(`joinCode_isPlane`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.TwoSorted

section Join

variable (g : SymPlGH.TwoSorted.GraphCode)

/-- **The code of a gadget joined at two vertices**: its ordinary code and one more edge between them, last. -/
def joinCode (u v : ShoreVertices g) : PlanarCounting.Statement.GraphCode where
  vertices := g.leftVertices + g.rightVertices
  edges := g.toOrdinaryCode.edges ++ [((finSumFinEquiv u).val, (finSumFinEquiv v).val)]

/-- Joining two shore vertices adds one edge. -/
theorem joinCode_length (u v : ShoreVertices g) : (joinCode g u v).edges.length = g.edges.length + 1 := by
  simp [joinCode, GraphCode.toOrdinaryCode]

/-- The old edges of the joined code are the old edges with their vertices renumbered. -/
theorem joinCode_getElem_old (u v : ShoreVertices g) {n : ℕ} (hn : n < (joinCode g u v).edges.length)
    (h : n < g.edges.length) :
    (joinCode g u v).edges[n] = (g.edges[n].1, g.leftVertices + g.edges[n].2) := by
  simp only [joinCode, GraphCode.toOrdinaryCode]
  rw [List.getElem_append_left (by simpa using h)]
  simp

/-- The new edge of the joined code joins the two chosen vertices. -/
theorem joinCode_getElem_new (u v : ShoreVertices g) (hn : g.edges.length < (joinCode g u v).edges.length) :
    (joinCode g u v).edges[g.edges.length] = ((finSumFinEquiv u).val, (finSumFinEquiv v).val) := by
  simp only [joinCode, GraphCode.toOrdinaryCode]
  rw [List.getElem_append_right (by simp)]
  simp

/-- The new edge of the joined code joins the two ports. -/
theorem joinCode_getElem_new' (u v : ShoreVertices g) {n : ℕ} (hn : n < (joinCode g u v).edges.length)
    (h : n = g.edges.length) : (joinCode g u v).edges[n] = ((finSumFinEquiv u).val, (finSumFinEquiv v).val) := by
  subst h
  exact joinCode_getElem_new g u v hn

/-- Joining two shore vertices of a valid code gives a valid code. -/
theorem joinCode_valid (h : g.Valid) (u v : ShoreVertices g) : (joinCode g u v).Valid := by
  intro e
  have he : e.val < g.edges.length + 1 := by
    have := e.isLt
    have hl := joinCode_length g u v
    omega
  simp only [List.get_eq_getElem]
  rcases Nat.lt_or_ge e.val g.edges.length with hlt | hge
  · rw [joinCode_getElem_old g u v e.isLt hlt]
    have hv := h ⟨e.val, hlt⟩
    simp only [List.get_eq_getElem] at hv
    change g.edges[e.val].1 < g.leftVertices + g.rightVertices ∧
      g.leftVertices + g.edges[e.val].2 < g.leftVertices + g.rightVertices
    omega
  · rw [joinCode_getElem_new' g u v e.isLt (by omega)]
    exact ⟨(finSumFinEquiv u).isLt, (finSumFinEquiv v).isLt⟩

/-- The edges of the joined code: the old edges in their order, then the new one. -/
def joinEdge (u v : ShoreVertices g) : Fin g.edges.length ⊕ Unit ≃ Fin (joinCode g u v).edges.length where
  toFun
    | .inl e => ⟨e.val, by rw [joinCode_length]; omega⟩
    | .inr _ => ⟨g.edges.length, by rw [joinCode_length]; omega⟩
  invFun x := if hx : x.val < g.edges.length then .inl ⟨x.val, hx⟩ else .inr ()
  left_inv x := by
    rcases x with e | u
    · simp [e.isLt]
    · simp
  right_inv x := by
    have hx := x.isLt
    have hl := joinCode_length g u v
    by_cases h : x.val < g.edges.length
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      change g.edges.length = x.val
      omega

/-- An old edge keeps its number in the joined code. -/
theorem joinEdge_inl_val (u v : ShoreVertices g) (e : Fin g.edges.length) : (joinEdge g u v (.inl e)).val = e.val :=
  rfl

/-- The new edge is numbered after the old edges. -/
theorem joinEdge_inr_val (u v : ShoreVertices g) (w : Unit) : (joinEdge g u v (.inr w)).val = g.edges.length :=
  rfl

end Join

section Plane

variable (G : PlaneInput) (ports : Fin 2 ↪ ShoreVertices G.val)

/-- The first boundary gap of two ordered ports. -/
def firstGap : Fin (2 - 1) := ⟨0, by decide⟩

/-- The vertices of the joined code: the ordered ports, then the other vertices, numbered as in the ordinary code. -/
def joinVertex : Fin 2 ⊕ {v : ShoreVertices G.val // v ∉ Set.range ports} ≃
    Fin (joinCode G.val (ports 0) (ports 1)).vertices :=
  (TwoSorted.orderedPortVertexEquiv ports).trans
    (finSumFinEquiv : Fin G.val.leftVertices ⊕ Fin G.val.rightVertices ≃ Fin (G.val.leftVertices + G.val.rightVertices))

/-- The joined vertex of a port or non-port vertex is its ordered position. -/
theorem joinVertex_apply (x : Fin 2 ⊕ {v : ShoreVertices G.val // v ∉ Set.range ports}) :
    (joinVertex G ports x : ℕ) = (finSumFinEquiv (TwoSorted.orderedPortVertexEquiv ports x) : ℕ) := rfl

/-- **The ordered drawing of the gadget with the new edge is the drawing of the joined code.** -/
def joinIncidence :
    PlanarHom.MultiGraph.IncidenceEquiv
      ((graphWithOrderedPorts G ports).withEdge (.inl (PlanarHom.Fisher.pathSource firstGap))
        (.inl (PlanarHom.Fisher.pathTarget firstGap)))
      (PlanarCounting.Statement.toPlanarHomGraph ((joinCode G.val (ports 0) (ports 1)).toGraph
        (joinCode_valid G.val (Classical.choose G.property) _ _))) where
  vertex := joinVertex G ports
  edge := joinEdge G.val (ports 0) (ports 1)
  src_eq x := by
    apply Fin.ext
    rw [joinVertex_apply]
    rcases x with e | w
    · change ((joinCode G.val (ports 0) (ports 1)).edges[e.val]'(by
          have := joinCode_length G.val (ports 0) (ports 1); omega)).1 =
        (finSumFinEquiv (TwoSorted.orderedPortVertexEquiv ports ((TwoSorted.orderedPortVertexEquiv ports).symm
          (Sum.inl ⟨(G.val.edges.get e).1, ((Classical.choose G.property) e).1⟩))) : ℕ)
      rw [Equiv.apply_symm_apply, joinCode_getElem_old G.val (ports 0) (ports 1) _ e.isLt]
      simp
    · change ((joinCode G.val (ports 0) (ports 1)).edges[G.val.edges.length]'(by
          have := joinCode_length G.val (ports 0) (ports 1); omega)).1 =
        (finSumFinEquiv (ports 0) : ℕ)
      rw [joinCode_getElem_new G.val (ports 0) (ports 1)]
  dst_eq x := by
    apply Fin.ext
    rw [joinVertex_apply]
    rcases x with e | w
    · change ((joinCode G.val (ports 0) (ports 1)).edges[e.val]'(by
          have := joinCode_length G.val (ports 0) (ports 1); omega)).2 =
        (finSumFinEquiv (TwoSorted.orderedPortVertexEquiv ports ((TwoSorted.orderedPortVertexEquiv ports).symm
          (Sum.inr ⟨(G.val.edges.get e).2, ((Classical.choose G.property) e).2⟩))) : ℕ)
      rw [Equiv.apply_symm_apply, joinCode_getElem_old G.val (ports 0) (ports 1) _ e.isLt]
      simp
    · change ((joinCode G.val (ports 0) (ports 1)).edges[G.val.edges.length]'(by
          have := joinCode_length G.val (ports 0) (ports 1); omega)).2 =
        (finSumFinEquiv (ports 1) : ℕ)
      rw [joinCode_getElem_new G.val (ports 0) (ports 1)]

/-- **The gadget joined at its two ports is plane**: the new edge runs along the boundary axis between the two ordered
ports (`OrderedBoundaryDrawing.addAdjacentEdge`). -/
theorem joinCode_isPlane (order : G.HasOrderedBoundary ports) :
    ((joinCode G.val (ports 0) (ports 1)).toGraph
      (joinCode_valid G.val (Classical.choose G.property) _ _)).IsPlane := by
  obtain ⟨D⟩ := exists_graphWithOrderedPorts_drawing G ports order
  exact ⟨PlanarCounting.Statement.fromPlanarHomDrawing
    ((D.addAdjacentEdge firstGap).drawing.transport (joinIncidence G ports))⟩

/-- **The joined gadget as a plane input.** -/
def joinInput (order : G.HasOrderedBoundary ports) : PlanarCounting.Statement.PlaneGraphInput :=
  ⟨joinCode G.val (ports 0) (ports 1), joinCode_valid G.val (Classical.choose G.property) _ _,
    joinCode_isPlane G ports order⟩

end Plane

end SymPlGH.Decision.Even.Open
