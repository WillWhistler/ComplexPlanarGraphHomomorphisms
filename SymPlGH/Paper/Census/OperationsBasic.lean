module

public import SymPlGH.Paper.Census.Interfaces

/-!
# The four operations on graph codes: lengths, validity and edge steps

Section 50.4. The edge occurrences of `g.addLoop v`, `g.addParallel i`, `g.addPendant v` and
`g.subdivide i` as lists, their validity, and the undirected edge steps of the graph of a valid
code read off its list of edge occurrences.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

namespace GraphCode

/-- Validity of a code, read off the members of its list of edge occurrences. -/
theorem valid_iff_mem (g : GraphCode) :
    g.Valid ↔ ∀ p ∈ g.edges, p.1 < g.vertices ∧ p.2 < g.vertices := by
  constructor
  · intro h p hp
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
    exact h k
  · intro h k
    exact h _ (List.get_mem _ _)

@[simp] theorem addLoop_vertices (g : GraphCode) (v : ℕ) : (GraphCode.addLoop g v).vertices = g.vertices :=
  rfl

@[simp] theorem addLoop_edges (g : GraphCode) (v : ℕ) : (GraphCode.addLoop g v).edges = g.edges ++ [(v, v)] :=
  rfl

@[simp] theorem addParallel_vertices (g : GraphCode) (i : ℕ) :
    (GraphCode.addParallel g i).vertices = g.vertices := rfl

@[simp] theorem addParallel_edges (g : GraphCode) (i : ℕ) :
    (GraphCode.addParallel g i).edges = g.edges ++ [g.edges.getD i (0, 0)] := rfl

@[simp] theorem addPendant_vertices (g : GraphCode) (v : ℕ) :
    (GraphCode.addPendant g v).vertices = g.vertices + 1 := rfl

@[simp] theorem addPendant_edges (g : GraphCode) (v : ℕ) :
    (GraphCode.addPendant g v).edges = g.edges ++ [(v, g.vertices)] := rfl

@[simp] theorem subdivide_vertices (g : GraphCode) (i : ℕ) :
    (GraphCode.subdivide g i).vertices = g.vertices + 1 := rfl

@[simp] theorem subdivide_edges (g : GraphCode) (i : ℕ) :
    (GraphCode.subdivide g i).edges = g.edges.set i ((g.edges.getD i (0, 0)).1, g.vertices) ++
      [(g.vertices, (g.edges.getD i (0, 0)).2)] := rfl

theorem apply_edges_length (g : GraphCode) (o : Op) :
    (GraphCode.apply g o).edges.length = g.edges.length + 1 := by
  cases o <;> simp [apply]

theorem getD_mem (g : GraphCode) {i : ℕ} (hi : i < g.edges.length) :
    g.edges.getD i (0, 0) ∈ g.edges := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem addLoop_valid {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices) :
    (GraphCode.addLoop g v).Valid := by
  rw [valid_iff_mem] at hg ⊢
  intro p hp
  simp only [addLoop_edges, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hg p hp
  · exact ⟨hv, hv⟩

theorem addParallel_valid {g : GraphCode} (hg : g.Valid) {i : ℕ} (hi : i < g.edges.length) :
    (GraphCode.addParallel g i).Valid := by
  rw [valid_iff_mem] at hg ⊢
  intro p hp
  simp only [addParallel_edges, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hg p hp
  · exact hg _ (getD_mem g hi)

theorem addPendant_valid {g : GraphCode} (hg : g.Valid) {v : ℕ} (hv : v < g.vertices) :
    (GraphCode.addPendant g v).Valid := by
  rw [valid_iff_mem] at hg ⊢
  intro p hp
  simp only [addPendant_edges, addPendant_vertices, List.mem_append, List.mem_singleton] at hp ⊢
  rcases hp with hp | rfl
  · exact ⟨(hg p hp).1.trans (Nat.lt_succ_self _), (hg p hp).2.trans (Nat.lt_succ_self _)⟩
  · exact ⟨hv.trans (Nat.lt_succ_self _), Nat.lt_succ_self _⟩

/-- An edge occurrence of a list after one entry is replaced: the new entry or an old one. -/
theorem mem_of_mem_set {l : List (ℕ × ℕ)} {i : ℕ} {y p : ℕ × ℕ} (hp : p ∈ l.set i y) :
    p = y ∨ p ∈ l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_set]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (List.getElem_mem _)

/-- An old edge occurrence survives replacing the entry `i`, unless it is that entry. -/
theorem mem_set_or_eq {l : List (ℕ × ℕ)} {i : ℕ} (y : ℕ × ℕ) {p : ℕ × ℕ} (hp : p ∈ l) :
    p = l.getD i (0, 0) ∨ p ∈ l.set i y := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  by_cases hik : i = k
  · subst hik
    exact Or.inl (List.getD_eq_getElem _ _ hk).symm
  · right
    have hk' : k < (l.set i y).length := by simpa using hk
    have := List.getElem_mem hk'
    rwa [List.getElem_set_ne hik] at this

theorem subdivide_valid {g : GraphCode} (hg : g.Valid) {i : ℕ} (hi : i < g.edges.length) :
    (GraphCode.subdivide g i).Valid := by
  rw [valid_iff_mem] at hg ⊢
  have hab := hg _ (getD_mem g hi)
  intro p hp
  simp only [subdivide_edges, subdivide_vertices, List.mem_append, List.mem_singleton] at hp ⊢
  rcases hp with hp | rfl
  · rcases mem_of_mem_set hp with rfl | hp
    · exact ⟨hab.1.trans (Nat.lt_succ_self _), Nat.lt_succ_self _⟩
    · exact ⟨(hg p hp).1.trans (Nat.lt_succ_self _), (hg p hp).2.trans (Nat.lt_succ_self _)⟩
  · exact ⟨Nat.lt_succ_self _, hab.2.trans (Nat.lt_succ_self _)⟩

theorem apply_valid {g : GraphCode} (hg : g.Valid) {o : Op} (ho : o.Fits g) : (GraphCode.apply g o).Valid := by
  cases o with
  | loop v => exact addLoop_valid hg ho
  | parallel i => exact addParallel_valid hg ho
  | pendant v => exact addPendant_valid hg ho
  | subdivide i => exact subdivide_valid hg ho

end GraphCode

/-- The edge steps of the graph of a valid code: two vertices are the ends, in either order, of
a member of the list of edge occurrences. -/
theorem toGraph_edgeStep_iff (g : GraphCode) (h : g.Valid) (u v : Fin g.vertices) :
    (g.toGraph h).EdgeStep u v ↔
      ∃ p ∈ g.edges, (p.1 = u.val ∧ p.2 = v.val) ∨ (p.1 = v.val ∧ p.2 = u.val) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨g.edges.get k, List.get_mem _ _, ?_⟩
    simpa [GraphCode.toGraph, Fin.ext_iff] using hk
  · rintro ⟨p, hp, hk⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
    refine ⟨k, ?_⟩
    simpa [GraphCode.toGraph, Fin.ext_iff] using hk

theorem MultiGraph.edgeStep_symm {V E : Type} {G : MultiGraph V E} {u v : V}
    (h : G.EdgeStep u v) : G.EdgeStep v u := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

theorem MultiGraph.reach_symm {V E : Type} {G : MultiGraph V E} {u v : V}
    (h : Relation.ReflTransGen G.EdgeStep u v) : Relation.ReflTransGen G.EdgeStep v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (MultiGraph.edgeStep_symm hstep) ih

/-- **Connectivity along a map of vertices**: if the ends of every edge step of `G` are joined in
`H` after the map, and every vertex of `H` is reached from an image, then `H` is preconnected
when `G` is. -/
theorem MultiGraph.preconnected_of_map {V E W F : Type} {G : MultiGraph V E} {H : MultiGraph W F}
    (f : V → W) (hf : ∀ a b, G.EdgeStep a b → Relation.ReflTransGen H.EdgeStep (f a) (f b))
    (hcover : ∀ w, ∃ u, Relation.ReflTransGen H.EdgeStep (f u) w) (hG : G.Preconnected) :
    H.Preconnected := by
  intro w₁ w₂
  obtain ⟨u₁, h₁⟩ := hcover w₁
  obtain ⟨u₂, h₂⟩ := hcover w₂
  exact (MultiGraph.reach_symm h₁).trans
    ((Relation.ReflTransGen.lift' f (fun a b h => hf a b h) _ _ (hG u₁ u₂)).trans h₂)

end SymPlGH.Paper.Census
