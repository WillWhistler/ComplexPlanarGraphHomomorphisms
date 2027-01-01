module

public import SymPlGH.Paper.Witnesses.OneFaceEmbedPlane
public import SymPlGH.Problem.OpenContourStarDrawing

/-!
# A sorted plane graph as a graph of the bipartite double, with an apex at ordered ports

A two-sorted graph code with `l` left and `r` right vertices is a graph code on `l + r`
vertices, the right vertex `j` numbered `l + j` (`Double.code`); its value for the bipartite
double of a block, with every vertex on its own shore, is its two-sorted value. If it has a
drawing with some left vertices in order on its boundary axis, the code with one more vertex,
the apex, joined to each of them, and once more to the first, is planar (`Double.apex_isPlane`):
the apex lies below the axis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph

namespace Double

variable (Q : SymPlGH.TwoSorted.GraphCode)

/-- The two-sorted code as a graph code: the right vertex `j` is `l + j`. -/
def code : GraphCode :=
  ⟨Q.leftVertices + Q.rightVertices, Q.edges.map fun e => (e.1, Q.leftVertices + e.2)⟩

theorem code_length : (code Q).edges.length = Q.edges.length := List.length_map _

theorem code_get (e : Fin (code Q).edges.length) :
    (code Q).edges.get e = ((Q.edges.get (Fin.cast (code_length Q) e)).1,
      Q.leftVertices + (Q.edges.get (Fin.cast (code_length Q) e)).2) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [code, List.getElem_map]
  rfl

variable {Q}

theorem code_valid (h : Q.Valid) : (code Q).Valid := by
  intro e
  rw [code_get]
  have := h (Fin.cast (code_length Q) e)
  show _ < Q.leftVertices + Q.rightVertices ∧ _ < Q.leftVertices + Q.rightVertices
  omega

/-- The two-sorted multigraph is the multigraph of the code. -/
def codeEquiv (h : Q.Valid) :
    IncidenceEquiv (toPlanarHomGraph (Q.toGraph h)) (codeGraph (code Q) (code_valid h)) where
  vertex := finSumFinEquiv
  edge := finCongr (code_length Q).symm
  src_eq e := by
    apply Fin.ext
    change ((code Q).edges.get _).1 = _
    rw [code_get]
    simp [SymPlGH.TwoSorted.GraphCode.toGraph, toPlanarHomGraph]
    rfl
  dst_eq e := by
    apply Fin.ext
    change ((code Q).edges.get _).2 = _
    rw [code_get]
    simp [SymPlGH.TwoSorted.GraphCode.toGraph, toPlanarHomGraph]
    rfl

/-! ### The apex -/

variable (Q)

/-- The apex code: the code, one more vertex `l + r`, and an edge from each listed vertex to it. -/
def apex (ports : List ℕ) : GraphCode :=
  ⟨Q.leftVertices + Q.rightVertices + 1,
    (code Q).edges ++ ports.map fun v => (v, Q.leftVertices + Q.rightVertices)⟩

variable {Q}

theorem apex_length (ports : List ℕ) :
    (apex Q ports).edges.length = (code Q).edges.length + ports.length := by
  simp [apex]

theorem apex_get_left (ports : List ℕ) {i : ℕ} (hi : i < (code Q).edges.length)
    (h : i < (apex Q ports).edges.length) :
    (apex Q ports).edges[i] = (code Q).edges[i] := by
  simp [apex, List.getElem_append_left hi]

theorem apex_get_right (ports : List ℕ) {i : ℕ} (hi : i < ports.length)
    (h : (code Q).edges.length + i < (apex Q ports).edges.length) :
    (apex Q ports).edges[(code Q).edges.length + i] =
        (ports[i], Q.leftVertices + Q.rightVertices) := by
  simp [apex, List.getElem_append_right]

theorem apex_valid (h : Q.Valid) {ports : List ℕ} (hp : ∀ v ∈ ports, v < Q.leftVertices) :
    (apex Q ports).Valid := by
  intro e
  rcases lt_or_ge e.val (code Q).edges.length with he | he
  · rw [List.get_eq_getElem, apex_get_left ports he]
    have := code_valid h ⟨e.val, he⟩
    simp only [List.get_eq_getElem] at this
    change _ < Q.leftVertices + Q.rightVertices + 1 ∧ _ < Q.leftVertices + Q.rightVertices + 1
    change _ < Q.leftVertices + Q.rightVertices ∧ _ < Q.leftVertices + Q.rightVertices at this
    omega
  · have hl : e.val < (code Q).edges.length + ports.length := lt_of_lt_of_eq e.isLt
        (apex_length ports)
    have hi : e.val - (code Q).edges.length < ports.length := by omega
    have hmem : ports[e.val - (code Q).edges.length] ∈ ports := List.getElem_mem hi
    have hv := hp _ hmem
    have key : (apex Q ports).edges.get e =
        (ports[e.val - (code Q).edges.length], Q.leftVertices + Q.rightVertices) := by
      rw [List.get_eq_getElem]
      simp only [apex]
      simp only [List.getElem_append_right he, List.getElem_map]
    rw [key]
    show _ < Q.leftVertices + Q.rightVertices + 1 ∧ _ < Q.leftVertices + Q.rightVertices + 1
    omega

variable {p : ℕ}

/-- The listed vertices of the apex: the ports in order, then the first port again. -/
def portList (P : Fin (p + 1) ↪ Fin Q.leftVertices) : List ℕ :=
  List.ofFn (fun i => (P i).val) ++ [(P 0).val]

theorem portList_length (P : Fin (p + 1) ↪ Fin Q.leftVertices) : (portList P).length =
    p + 1 + 1 := by
  simp [portList]

theorem portList_lt (P : Fin (p + 1) ↪ Fin Q.leftVertices) : ∀ v ∈ portList P, v <
    Q.leftVertices := by
  intro v hv
  simp only [portList, List.mem_append, List.mem_ofFn, List.mem_singleton] at hv
  rcases hv with ⟨i, rfl⟩ | rfl
  · exact (P i).isLt
  · exact (P 0).isLt

theorem portList_get (P : Fin (p + 1) ↪ Fin Q.leftVertices) (i : Fin (p + 1))
    (h : i.val < (portList P).length) : (portList P)[i.val] = (P i).val := by
  simp only [portList]
  rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

theorem portList_get_last (P : Fin (p + 1) ↪ Fin Q.leftVertices)
    (h : p + 1 < (portList P).length) : (portList P)[p + 1] = (P 0).val := by
  simp only [portList]
  rw [List.getElem_append_right (by simp)]
  simp

theorem apex_valid' (h : Q.Valid) (P : Fin (p + 1) ↪ Fin Q.leftVertices) :
    (apex Q (portList P)).Valid := apex_valid h (portList_lt P)

/-- The apex graph is the exterior star of the two-sorted graph at the ports. -/
def apexEquiv (h : Q.Valid) (P : Fin (p + 1) ↪ Fin Q.leftVertices) :
    IncidenceEquiv (SymPlGH.exteriorStar (toPlanarHomGraph (Q.toGraph h))
        (P.trans Function.Embedding.inl))
      (codeGraph (apex Q (portList P)) (apex_valid' h P)) where
  vertex := (Equiv.sumCongr finSumFinEquiv finOneEquiv.symm).trans finSumFinEquiv
  edge := ((Equiv.sumCongr (finCongr (code_length Q).symm)
    ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)).trans
        finSumFinEquiv).trans
      (finCongr (by rw [apex_length, portList_length]))
  src_eq e := by
    apply Fin.ext
    change ((apex Q (portList P)).edges.get _).1 = _
    rw [List.get_eq_getElem]
    rcases e with e | (i | u)
    · have he : e.val < (code Q).edges.length := by rw [code_length]; exact e.isLt
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [apex_get_left _ he]
      simp [code, SymPlGH.exteriorStar, SymPlGH.TwoSorted.GraphCode.toGraph, toPlanarHomGraph]
      rfl
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
          Equiv.refl_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd]
      rw [apex_get_right _ (by rw [portList_length]; omega)]
      simp only [portList_get]
      rfl
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd]
      rw [apex_get_right _ (by rw [portList_length]; omega)]
      simp only [Fin.val_eq_zero, add_zero, portList_get_last]
      rfl
  dst_eq e := by
    apply Fin.ext
    change ((apex Q (portList P)).edges.get _).2 = _
    rw [List.get_eq_getElem]
    rcases e with e | (i | u)
    · have he : e.val < (code Q).edges.length := by rw [code_length]; exact e.isLt
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [apex_get_left _ he]
      simp [code, SymPlGH.exteriorStar, SymPlGH.TwoSorted.GraphCode.toGraph, toPlanarHomGraph]
      rfl
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
          Equiv.refl_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd]
      rw [apex_get_right _ (by rw [portList_length]; omega)]
      rfl
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd]
      rw [apex_get_right _ (by rw [portList_length]; omega)]
      rfl

/-- **The apex graph is planar** when the ports are in order on the boundary axis of a drawing. -/
theorem apex_planar (h : Q.Valid) (P : Fin (p + 1) ↪ Fin Q.leftVertices)
    (D : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (Q.toGraph h))
        (P.trans Function.Embedding.inl)) :
    (codeGraph (apex Q (portList P)) (apex_valid' h P)).Planar :=
  ⟨D.exteriorStar.transport (apexEquiv h P)⟩

end Double

end SymPlGH.Paper.Witnesses
