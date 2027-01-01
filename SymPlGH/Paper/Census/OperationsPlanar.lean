module

public import SymPlGH.Paper.Census.LoopPendantParities
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import SymPlGH.Statement.PlaneGraphInjectiveSubgraph
public import SymPlGH.Statement.PlaneGraphSelectiveSubdivision
public import SymPlGH.Statement.PlaneGraphUnsubdivide
public import PlanarHom.FisherLeafAttachments
public import PlanarHom.PlanarRibbonExistence

/-!
# The four operations keep planarity, both ways

Section 50.4. A code has a plane drawing exactly when the result of adding a loop, a parallel edge
occurrence or a pendant edge, or of subdividing an edge occurrence, has one
(`operationsPlanar`).

One direction restricts a drawing: the code is a subgraph of the result of adding a loop, a
parallel edge or a pendant edge, and the subdivision of all edge occurrences of the code is a
subgraph of a subdivision of the result of subdividing one edge occurrence, from which the drawing
of the code is recovered (`MultiGraph.IsPlane.of_subdivide`). The other direction draws the new
edge: rooted attachment of a loop or of a leaf at a vertex (`Planar.addIndexedLoops`,
`Planar.addLeaves`), a second copy of an edge occurrence inside its ribbon
(`Planar.replicateOccurrences`), and the subdivision of one selected edge occurrence
(`MultiGraph.IsPlane.subdivideSelected`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

/-- Planarity passes to a graph that embeds by maps of vertices and edge occurrences with left
inverses, keeping both ends. -/
theorem MultiGraph.isPlane_of_embedding {V E V' E' : Type} {G : MultiGraph V E}
    {H : MultiGraph V' E'} (hG : G.IsPlane) (vertex : V' → V) (edge : E' → E) (vinv : V → V')
    (einv : E → E') (hvinv : ∀ x, vinv (vertex x) = x) (heinv : ∀ x, einv (edge x) = x)
    (hsrc : ∀ e, G.src (edge e) = vertex (H.src e)) (hdst : ∀ e, G.dst (edge e) = vertex (H.dst e)) :
    H.IsPlane :=
  hG.of_injectiveGraphMap vertex edge (Function.LeftInverse.injective hvinv)
    (Function.LeftInverse.injective heinv) hsrc hdst

namespace GraphCode

/-- An index below `n + 1` is an old index or the new one. -/
theorem fin_cases_of_eq_succ {m n : ℕ} (hmn : m = n + 1) (k : Fin m) :
    (∃ j : Fin n, k = ⟨j.val, by omega⟩) ∨ k = ⟨n, by omega⟩ := by
  by_cases hk : k.val < n
  · exact Or.inl ⟨⟨k.val, hk⟩, rfl⟩
  · exact Or.inr (Fin.ext (by have := k.isLt; simp only; omega))

/-! ### A loop -/

theorem addLoop_plane_iff {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices)
    (h : (addLoop g v).Valid) :
    ((addLoop g v).toGraph h).IsPlane ↔ (g.toGraph hg).IsPlane := by
  have hlen : (addLoop g v).edges.length = g.edges.length + 1 := by simp
  constructor
  · intro hp
    exact hp.of_injectiveGraphMap loopVertex (fun k => ⟨k.val, by simp⟩)
      (fun _ _ hxy => Fin.ext (by simpa [loopVertex, Fin.ext_iff] using hxy))
      (fun _ _ hxy => Fin.ext (by simpa [Fin.ext_iff] using hxy))
      (fun k => addLoop_src_old hg h k) (fun k => addLoop_dst_old hg h k)
  · intro hp
    have hQ := fromPlanarHomGraph_isPlane
      ((toPlanarHomGraph_planar hp).addIndexedLoops (fun _ : Unit => (⟨v, hv⟩ : Fin g.vertices)))
    refine MultiGraph.isPlane_of_embedding hQ
      (fun w => (⟨w.val, by simpa using w.isLt⟩ : Fin g.vertices))
      (fun k => if hk : k.val < g.edges.length then Sum.inl ⟨k.val, hk⟩ else Sum.inr ())
      loopVertex (Sum.elim (fun k => ⟨k.val, by simp⟩) (fun _ => ⟨g.edges.length, by simp⟩))
      (fun _ => rfl) ?_ ?_ ?_
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · simp
      · simp
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · simp only [j.isLt, ↓reduceDIte]
        rw [addLoop_src_old hg h j]; rfl
      · simp only [lt_self_iff_false, ↓reduceDIte]
        rw [addLoop_src_new hv h]; rfl
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · simp only [j.isLt, ↓reduceDIte]
        rw [addLoop_dst_old hg h j]; rfl
      · simp only [lt_self_iff_false, ↓reduceDIte]
        rw [addLoop_dst_new hv h]; rfl

/-! ### A pendant edge -/

theorem addPendant_plane_iff {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices)
    (h : (addPendant g v).Valid) :
    ((addPendant g v).toGraph h).IsPlane ↔ (g.toGraph hg).IsPlane := by
  have hlen : (addPendant g v).edges.length = g.edges.length + 1 := by simp
  have hvert : (addPendant g v).vertices = g.vertices + 1 := rfl
  constructor
  · intro hp
    exact hp.of_injectiveGraphMap pendantVertex (fun k => ⟨k.val, by simp⟩)
      (fun _ _ hxy => Fin.ext (by simpa [pendantVertex, Fin.ext_iff] using hxy))
      (fun _ _ hxy => Fin.ext (by simpa [Fin.ext_iff] using hxy))
      (fun k => addPendant_src_old hg h k) (fun k => addPendant_dst_old hg h k)
  · intro hp
    have hQ := fromPlanarHomGraph_isPlane
      ((toPlanarHomGraph_planar hp).addLeaves (fun _ : Unit => (⟨v, hv⟩ : Fin g.vertices))
        (fun _ => true))
    refine MultiGraph.isPlane_of_embedding hQ
      (fun w => if hw : w.val < g.vertices then Sum.inl ⟨w.val, hw⟩ else Sum.inr ())
      (fun k => if hk : k.val < g.edges.length then Sum.inl ⟨k.val, hk⟩ else Sum.inr ())
      (Sum.elim pendantVertex (fun _ => pendantLast))
      (Sum.elim (fun k => ⟨k.val, by simp⟩) (fun _ => ⟨g.edges.length, by simp⟩))
      ?_ ?_ ?_ ?_
    · intro w
      rcases fin_cases_of_eq_succ hvert w with ⟨u, rfl⟩ | rfl
      · simp only [u.isLt, ↓reduceDIte]; rfl
      · simp only [lt_self_iff_false, ↓reduceDIte]; rfl
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · simp
      · simp
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · rw [addPendant_src_old hg h j]
        simp [pendantVertex, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.addLeaves]
      · rw [addPendant_src_new hv h]
        simp [pendantVertex, hv, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.addLeaves]
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · rw [addPendant_dst_old hg h j]
        simp [pendantVertex, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.addLeaves]
      · rw [addPendant_dst_new h]
        simp [pendantLast, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.addLeaves]

/-! ### A parallel edge occurrence -/

section Parallel

variable {g : GraphCode} (hg : g.Valid) {i : ℕ} (hi : i < g.edges.length)
  (h : (addParallel g i).Valid)

/-- The vertices of `g` as vertices of `addParallel g i`. -/
def parallelVertex (u : Fin g.vertices) : Fin (addParallel g i).vertices := ⟨u.val, by simp⟩

theorem addParallel_src_old (k : Fin g.edges.length) :
    ((addParallel g i).toGraph h).src ⟨k, by simp⟩ = parallelVertex ((g.toGraph hg).src k) :=
  Fin.ext (by simp [GraphCode.toGraph, parallelVertex, List.getElem_append_left k.isLt])

theorem addParallel_dst_old (k : Fin g.edges.length) :
    ((addParallel g i).toGraph h).dst ⟨k, by simp⟩ = parallelVertex ((g.toGraph hg).dst k) :=
  Fin.ext (by simp [GraphCode.toGraph, parallelVertex, List.getElem_append_left k.isLt])

theorem addParallel_src_new :
    ((addParallel g i).toGraph h).src ⟨g.edges.length, by simp⟩ =
      parallelVertex ((g.toGraph hg).src ⟨i, hi⟩) :=
  Fin.ext (by simp [GraphCode.toGraph, parallelVertex, List.getElem?_eq_getElem hi])

theorem addParallel_dst_new :
    ((addParallel g i).toGraph h).dst ⟨g.edges.length, by simp⟩ =
      parallelVertex ((g.toGraph hg).dst ⟨i, hi⟩) :=
  Fin.ext (by simp [GraphCode.toGraph, parallelVertex, List.getElem?_eq_getElem hi])

/-- Copy counts: two for the occurrence `i`, one for the others. -/
def parallelCount (e : Fin g.edges.length) : ℕ := if e.val = i then 2 else 1

theorem one_le_parallelCount (e : Fin g.edges.length) : 1 ≤ parallelCount (i := i) e := by
  unfold parallelCount; split <;> omega

/-- The occurrences of `addParallel g i` as copies of the occurrences of `g`: the new occurrence
is the second copy of `i`. -/
def parallelEdge (k : Fin (addParallel g i).edges.length) :
    Σ e : Fin g.edges.length, Fin (parallelCount (i := i) e) :=
  if hk : k.val < g.edges.length then ⟨⟨k.val, hk⟩, ⟨0, one_le_parallelCount _⟩⟩
  else ⟨⟨i, hi⟩, ⟨1, by simp [parallelCount]⟩⟩

theorem parallelEdge_old (j : Fin g.edges.length) :
    parallelEdge hi ⟨j.val, by simp⟩ = ⟨j, ⟨0, one_le_parallelCount _⟩⟩ :=
  dite_eq_left_of_eq_true (eq_true j.isLt)

theorem parallelEdge_new :
    parallelEdge hi ⟨g.edges.length, by simp⟩ = ⟨⟨i, hi⟩, ⟨1, by simp [parallelCount]⟩⟩ :=
  dite_eq_right_of_eq_false (eq_false (lt_irrefl _))

include hi in
theorem addParallel_plane_iff :
    ((addParallel g i).toGraph h).IsPlane ↔ (g.toGraph hg).IsPlane := by
  have hlen : (addParallel g i).edges.length = g.edges.length + 1 := by simp
  constructor
  · intro hp
    exact hp.of_injectiveGraphMap parallelVertex (fun k => ⟨k.val, by simp⟩)
      (fun _ _ hxy => Fin.ext (by simpa [parallelVertex, Fin.ext_iff] using hxy))
      (fun _ _ hxy => Fin.ext (by simpa [Fin.ext_iff] using hxy))
      (fun k => addParallel_src_old hg h k) (fun k => addParallel_dst_old hg h k)
  · intro hp
    have hQ := fromPlanarHomGraph_isPlane
      ((toPlanarHomGraph_planar hp).replicateOccurrences (parallelCount (i := i)))
    refine MultiGraph.isPlane_of_embedding hQ
      (fun w => (⟨w.val, by simpa using w.isLt⟩ : Fin g.vertices))
      (parallelEdge hi) parallelVertex
      (fun p => if p.2.val = 1 then ⟨g.edges.length, by simp⟩ else ⟨p.1.val, by simp⟩)
      (fun _ => rfl) ?_ ?_ ?_
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · rw [parallelEdge_old]; simp
      · rw [parallelEdge_new]; simp
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · rw [addParallel_src_old hg h j, parallelEdge_old]
        simp [parallelVertex, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.replicateOccurrences]
      · rw [addParallel_src_new hg hi h, parallelEdge_new]
        simp [parallelVertex, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.replicateOccurrences]
    · intro k
      rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
      · rw [addParallel_dst_old hg h j, parallelEdge_old]
        simp [parallelVertex, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.replicateOccurrences]
      · rw [addParallel_dst_new hg hi h, parallelEdge_new]
        simp [parallelVertex, fromPlanarHomGraph, toPlanarHomGraph,
          PlanarHom.MultiGraph.replicateOccurrences]

end Parallel

/-! ### A subdivided edge occurrence -/

section Subdivide

variable {g : GraphCode} (hg : g.Valid) {i : ℕ} (hi : i < g.edges.length)
  (h : (subdivide g i).Valid)

/-- The vertices of `g` as vertices of `subdivide g i`. -/
def subVertex (u : Fin g.vertices) : Fin (subdivide g i).vertices :=
  ⟨u.val, by simp only [subdivide_vertices]; omega⟩

/-- The new vertex of `subdivide g i`. -/
def subLast : Fin (subdivide g i).vertices := ⟨g.vertices, by simp⟩

theorem subdivide_length : (subdivide g i).edges.length = g.edges.length + 1 := by simp

theorem subdivide_src_old (k : Fin g.edges.length) (hk : k.val ≠ i) :
    ((subdivide g i).toGraph h).src ⟨k, by simp⟩ = subVertex ((g.toGraph hg).src k) :=
  Fin.ext (by simp [GraphCode.toGraph, subVertex, List.getElem_append_left,
    Ne.symm hk])

theorem subdivide_dst_old (k : Fin g.edges.length) (hk : k.val ≠ i) :
    ((subdivide g i).toGraph h).dst ⟨k, by simp⟩ = subVertex ((g.toGraph hg).dst k) :=
  Fin.ext (by simp [GraphCode.toGraph, subVertex, List.getElem_append_left,
    Ne.symm hk])

include hi in
theorem subdivide_getElem_mid :
    (subdivide g i).edges[i]'(by simp; omega) = ((g.edges.getD i (0, 0)).1, g.vertices) := by
  simp only [subdivide_edges]
  rw [List.getElem_append_left (by simpa using hi)]
  simp

theorem subdivide_src_mid :
    ((subdivide g i).toGraph h).src ⟨i, by simp; omega⟩ = subVertex ((g.toGraph hg).src ⟨i, hi⟩) := by
  refine Fin.ext ?_
  have := subdivide_getElem_mid hi
  simp only [GraphCode.toGraph, List.get_eq_getElem, this, subVertex]
  simp [List.getElem?_eq_getElem hi]

theorem subdivide_dst_mid :
    ((subdivide g i).toGraph h).dst ⟨i, by simp; omega⟩ = subLast := by
  refine Fin.ext ?_
  have := subdivide_getElem_mid hi
  simp only [GraphCode.toGraph, List.get_eq_getElem, this, subLast]

theorem subdivide_src_new :
    ((subdivide g i).toGraph h).src ⟨g.edges.length, by simp⟩ = subLast :=
  Fin.ext (by simp [GraphCode.toGraph, subLast])

theorem subdivide_dst_new :
    ((subdivide g i).toGraph h).dst ⟨g.edges.length, by simp⟩ =
      subVertex ((g.toGraph hg).dst ⟨i, hi⟩) :=
  Fin.ext (by simp [GraphCode.toGraph, subVertex, List.getElem?_eq_getElem hi])

/-- The occurrence `i` of `g`, selected. -/
def selI : Fin g.edges.length → Bool := fun e => decide (e.val = i)

/-- The occurrences of `subdivide g i` other than its two halves of `i`, selected. -/
def selRest : Fin (subdivide g i).edges.length → Bool :=
  fun e => decide (e.val ≠ i ∧ e.val ≠ g.edges.length)

include hi in
/-- **Drawing the subdivision**: subdivide the occurrence `i` in a drawing of `g`. -/
theorem subdivide_plane_of (hp : (g.toGraph hg).IsPlane) : ((subdivide g i).toGraph h).IsPlane := by
  have hlen := subdivide_length (g := g) (i := i)
  have hvert : (subdivide g i).vertices = g.vertices + 1 := rfl
  have hS := hp.subdivideSelected (selI (i := i))
  refine MultiGraph.isPlane_of_embedding hS
    (fun w => if hw : w.val < g.vertices then Sum.inl ⟨w.val, hw⟩
      else Sum.inr ⟨⟨i, hi⟩, by simp [selI]⟩)
    (fun k => if hk : k.val < g.edges.length then
        (if hki : k.val = i then Sum.inr (⟨⟨i, hi⟩, by simp [selI]⟩, false)
          else Sum.inl ⟨⟨k.val, hk⟩, by simp [selI, hki]⟩)
      else Sum.inr (⟨⟨i, hi⟩, by simp [selI]⟩, true))
    (Sum.elim subVertex (fun _ => subLast))
    (Sum.elim (fun u => ⟨u.val.val, by simp⟩)
      (fun p => if p.2 then ⟨g.edges.length, by simp⟩ else ⟨i, by simp; omega⟩))
    ?_ ?_ ?_ ?_
  · intro w
    rcases fin_cases_of_eq_succ hvert w with ⟨u, rfl⟩ | rfl
    · simp only [u.isLt, ↓reduceDIte]; rfl
    · simp only [lt_self_iff_false, ↓reduceDIte]; rfl
  · intro k
    rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
    · by_cases hji : j.val = i
      · simp [hji, hi]
      · simp [hji]
    · simp
  · intro k
    rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
    · by_cases hji : j.val = i
      · have hj : j = ⟨i, hi⟩ := Fin.ext hji
        subst hj
        rw [subdivide_src_mid hg hi h]
        simp [subVertex, MultiGraph.subdivideSelected, hi]
      · rw [subdivide_src_old hg h j hji]
        simp [subVertex, MultiGraph.subdivideSelected, hji]
    · rw [subdivide_src_new h]
      simp [subLast, MultiGraph.subdivideSelected]
  · intro k
    rcases fin_cases_of_eq_succ hlen k with ⟨j, rfl⟩ | rfl
    · by_cases hji : j.val = i
      · have hj : j = ⟨i, hi⟩ := Fin.ext hji
        subst hj
        rw [subdivide_dst_mid hi h]
        simp [subLast, MultiGraph.subdivideSelected, hi]
      · rw [subdivide_dst_old hg h j hji]
        simp [subVertex, MultiGraph.subdivideSelected, hji]
    · rw [subdivide_dst_new hg hi h]
      simp [subVertex, MultiGraph.subdivideSelected]

include hi in
/-- **Recovering the drawing**: the subdivision of every occurrence of `g` is a subgraph of
`subdivide g i` with every occurrence other than its two halves of `i` subdivided. -/
theorem plane_of_subdivide (hp : ((subdivide g i).toGraph h).IsPlane) : (g.toGraph hg).IsPlane := by
  have hlen := subdivide_length (g := g) (i := i)
  have hvert : (subdivide g i).vertices = g.vertices + 1 := rfl
  have hT := hp.subdivideSelected (selRest (g := g) (i := i))
  refine MultiGraph.IsPlane.of_subdivide (MultiGraph.isPlane_of_embedding hT
    (Sum.elim (fun u => Sum.inl (subVertex u))
      (fun e => if he : e.val = i then Sum.inl subLast
        else Sum.inr ⟨⟨e.val, by simp⟩, by simp [selRest, he, e.isLt.ne]⟩))
    (fun p => if he : p.1.val = i then
        Sum.inl ⟨if p.2 then ⟨g.edges.length, by simp⟩ else ⟨i, by simp; omega⟩,
          by cases p.2 <;> simp [selRest]⟩
      else Sum.inr (⟨⟨p.1.val, by simp⟩, by simp [selRest, he, p.1.isLt.ne]⟩, p.2))
    (Sum.elim (fun w => if hw : w.val < g.vertices then Sum.inl ⟨w.val, hw⟩ else Sum.inr ⟨i, hi⟩)
      (fun s => Sum.inr ⟨s.val.val, by
        have h1 := s.val.isLt
        have h2 := s.property
        simp only [selRest, decide_eq_true_eq] at h2
        simp only [subdivide_length] at h1
        omega⟩))
    (Sum.elim (fun u => (⟨i, hi⟩, decide (u.val.val = g.edges.length)))
      (fun q => (⟨q.1.val.val, by
        have h1 := q.1.val.isLt
        have h2 := q.1.property
        simp only [selRest, decide_eq_true_eq] at h2
        simp only [subdivide_length] at h1
        omega⟩, q.2)))
    ?_ ?_ ?_ ?_)
  · rintro (u | e)
    · simp [subVertex]
    · by_cases he : e.val = i
      · have : e = ⟨i, hi⟩ := Fin.ext he
        subst this
        simp [subLast]
      · simp [he]
  · rintro ⟨e, b⟩
    by_cases he : e.val = i
    · have : e = ⟨i, hi⟩ := Fin.ext he
      subst this
      cases b <;> simp [hi.ne]
    · simp [he]
  · rintro ⟨e, b⟩
    by_cases he : e.val = i
    · have : e = ⟨i, hi⟩ := Fin.ext he
      subst this
      cases b
      · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, MultiGraph.subdivideSelected,
          MultiGraph.subdivide, Sum.elim_inl]
        rw [subdivide_src_mid hg hi h]
      · simp only [↓reduceDIte, ↓reduceIte, MultiGraph.subdivideSelected,
          MultiGraph.subdivide, Sum.elim_inr]
        rw [subdivide_src_new h]
    · cases b
      · simp only [he, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, MultiGraph.subdivideSelected,
          MultiGraph.subdivide, Sum.elim_inl]
        rw [subdivide_src_old hg h e he]
      · simp [he, MultiGraph.subdivideSelected, MultiGraph.subdivide]
  · rintro ⟨e, b⟩
    by_cases he : e.val = i
    · have : e = ⟨i, hi⟩ := Fin.ext he
      subst this
      cases b
      · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, MultiGraph.subdivideSelected,
          MultiGraph.subdivide, Sum.elim_inr]
        rw [subdivide_dst_mid hi h]
      · simp only [↓reduceDIte, ↓reduceIte, MultiGraph.subdivideSelected,
          MultiGraph.subdivide, Sum.elim_inl]
        rw [subdivide_dst_new hg hi h]
    · cases b
      · simp [he, MultiGraph.subdivideSelected, MultiGraph.subdivide]
      · simp only [he, ↓reduceDIte, ↓reduceIte, MultiGraph.subdivideSelected,
          MultiGraph.subdivide, Sum.elim_inl]
        rw [subdivide_dst_old hg h e he]

include hi in
theorem subdivide_plane_iff :
    ((subdivide g i).toGraph h).IsPlane ↔ (g.toGraph hg).IsPlane :=
  ⟨plane_of_subdivide hg hi h, subdivide_plane_of hg hi h⟩

end Subdivide

theorem planeCode_iff (g : GraphCode) (hg : g.Valid) :
    PlaneCode g ↔ (g.toGraph hg).IsPlane :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hg, h⟩⟩

end GraphCode

open GraphCode

/-- **The operations keep planarity, both ways** (Section 50.4). -/
theorem operationsPlanar : OperationsPlanarStatement := by
  intro g o hg ho _
  have h' := apply_valid hg ho
  rw [planeCode_iff _ h', planeCode_iff _ hg]
  cases o with
  | loop v => exact addLoop_plane_iff hg ho h'
  | parallel i => exact addParallel_plane_iff hg ho h'
  | pendant v => exact addPendant_plane_iff hg ho h'
  | subdivide i => exact subdivide_plane_iff hg ho h'

end SymPlGH.Paper.Census
