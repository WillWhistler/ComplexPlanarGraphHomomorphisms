module

public import SymPlGH.Decision.Negative.Candidate
public import SymPlGH.Problem.TypedBoundaryPadding

/-!
# Two-mark values of graphs and of candidates

See Section 43. Both modes read a two-mark graph through one sum (`gval`): over the
colourings of the inner vertices, a weight at each inner vertex times the edge table at the two
ends of every edge, the marks coloured `x`. The ordinary value has weight one
(`boundaryGraphValue_eq_gval`); the sorted value at colours of the declared shore has the sort
indicator (`typedBoundaryGraphValue_eq_gval`). The sum is unchanged by relabelling vertices and
edges (`gval_iso`).

The inner graph of a candidate (`Cand.innerGraph`, on `Fin 2 ⊕ Fin k` with the edges `Fin m`)
is the apex graph without the apex, relabelled (`gval_apexFree`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open PlanarHom SymPlGH
open scoped Classical

section Gval

variable {V V' E E' C K : Type} [Fintype V] [Fintype V'] [Fintype E] [Fintype E'] [Fintype C]
  [CommSemiring K]

/-- **The two-mark sum** of a graph with vertex weights. -/
def gval (G : MultiGraph (Fin 2 ⊕ V) E) (W : Matrix C C K) (wt : V → C → K)
    (x : Fin 2 → C) : K :=
  ∑ f : V → C, (∏ v, wt v (f v)) *
    ∏ e, W (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e))

/-- Isomorphic boundary graphs have the same value. -/
theorem gval_iso (G : MultiGraph (Fin 2 ⊕ V) E) (G' : MultiGraph (Fin 2 ⊕ V') E')
    (σ : V ≃ V') (τ : E ≃ E') (hs : ∀ e, G'.src (τ e) = Sum.map id σ (G.src e))
    (hd : ∀ e, G'.dst (τ e) = Sum.map id σ (G.dst e)) (W : Matrix C C K) (wt : V → C → K)
    (wt' : V' → C → K) (hw : ∀ v c, wt' (σ v) c = wt v c) (x : Fin 2 → C) :
    gval G' W wt' x = gval G W wt x := by
  unfold gval
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl C)).symm _ _ fun f => ?_
  have hf : ∀ u : Fin 2 ⊕ V, Sum.elim x f (Sum.map id σ u) =
      Sum.elim x ((σ.arrowCongr (Equiv.refl C)).symm f) u := by
    rintro (i | v) <;> simp [Equiv.arrowCongr]
  congr 1
  · exact (Fintype.prod_equiv σ _ _ fun v => by simp [Equiv.arrowCongr, hw]).symm
  · refine (Fintype.prod_equiv τ _ _ fun e => ?_).symm
    rw [hs, hd, hf, hf]
/-- The ordinary value is the two-mark sum with weight one. -/
theorem boundaryGraphValue_eq_gval (G : MultiGraph (Fin 2 ⊕ V) E) (W : Matrix C C K)
    (x : Fin 2 → C) :
    boundaryGraphValue G (fun _ => W) (fun _ => 1) x = gval G W (fun _ _ => 1) x := rfl

/-- The sorted value at colours of the declared shores is the two-mark sum with the sort
indicator. -/
theorem typedBoundaryGraphValue_eq_gval {S : Type} (G : MultiGraph (Fin 2 ⊕ V) E)
    (W : Matrix C C K) (tag : C → S) (sort : Fin 2 ⊕ V → S) (x : Fin 2 → C)
    (fits : ∀ i, tag (x i) = sort (.inl i)) :
    typedBoundaryGraphValue G (fun _ => W) tag sort x =
      gval G W (fun v c => if tag c = sort (.inr v) then 1 else 0) x := by
  rw [typedBoundaryGraphValue_eq_pinned G _ tag sort x fits]
  rfl


end Gval

namespace Cand

variable (c : Cand)

/-- The vertex of a vertex code below `k + 2`. -/
def dec (v : ℕ) : Fin 2 ⊕ Fin c.k :=
  if h : v < 2 then .inl ⟨v, h⟩ else if h' : v < c.k + 2 then .inr ⟨v - 2, by omega⟩
  else .inl 0

/-- **The inner graph** of a candidate. -/
def innerGraph : MultiGraph (Fin 2 ⊕ Fin c.k) (Fin c.m) where
  src e := c.dec (c.edges.getD e.val (0, 0)).1
  dst e := c.dec (c.edges.getD e.val (0, 0)).2

variable {c}

/-- A code below `k + 2` is the vertex it decodes to. -/
theorem vtx_eq_some_dec {v : ℕ} (hv : v < c.k + 2) : c.vtx v = some (c.dec v) := by
  unfold vtx dec
  split_ifs <;> rfl

/-- The edges of the inner graph in range. -/
def EdgesIn (c : Cand) : Prop := ∀ p ∈ c.edges, p.1 < c.k + 2 ∧ p.2 < c.k + 2

/-- The candidate graph has the source of the inner graph at inner edges. -/
theorem graph_src_inner (hE : c.EdgesIn) (e : Fin c.m) :
    c.graph.src ⟨e.val, by omega⟩ = some (c.innerGraph.src e) := by
  simp only [graph, Cand.innerGraph]
  have h1 : 2 * e.val / 2 = e.val := by omega
  have h2 : 2 * e.val % 2 = 0 := by omega
  simp only [hostN, h1, h2, e.isLt, ↓reduceIte]
  exact vtx_eq_some_dec (hE _ (getD_mem_edges e.isLt)).1

/-- The candidate graph has the target of the inner graph at inner edges. -/
theorem graph_dst_inner (hE : c.EdgesIn) (e : Fin c.m) :
    c.graph.dst ⟨e.val, by omega⟩ = some (c.innerGraph.dst e) := by
  simp only [graph, Cand.innerGraph]
  have h1 : (2 * e.val + 1) / 2 = e.val := by omega
  have h2 : ¬ (2 * e.val + 1) % 2 = 0 := by omega
  simp only [hostN, h1, h2, e.isLt, ↓reduceIte]
  exact vtx_eq_some_dec (hE _ (getD_mem_edges e.isLt)).2

/-- The apex edges of the candidate graph have no source vertex. -/
theorem graph_src_apex (e : Fin (c.m + 2)) (he : c.m ≤ e.val) : c.graph.src e = none := by
  simp only [graph]
  have h1 : 2 * e.val / 2 = e.val := by omega
  have h2 : 2 * e.val % 2 = 0 := by omega
  have h3 : ¬ e.val < c.m := by omega
  simp only [hostN, h1, h2, h3, ↓reduceIte]
  simp [vtx]

/-- The inner edges of the apex graph are the edges of the inner graph. -/
def innerEdgeEquiv (hE : c.EdgesIn) :
    Fin c.m ≃ {e : Fin (c.m + 2) // c.graph.src e ≠ none ∧ c.graph.dst e ≠ none} where
  toFun e := ⟨⟨e.val, by omega⟩, by rw [graph_src_inner hE]; simp,
    by rw [graph_dst_inner hE]; simp⟩
  invFun e := ⟨e.val.val, by
    by_contra h
    exact e.property.1 (graph_src_apex e.val (by omega))⟩
  left_inv e := rfl
  right_inv e := rfl

/-- **The apex graph without the apex is the inner graph**, for the two-mark sum. -/
theorem gval_apexFree {C K : Type} [Fintype C] [CommSemiring K] (hE : c.EdgesIn)
    (W : Matrix C C K) (wt : Fin c.k → C → K) (x : Fin 2 → C) :
    gval (apexFreeGraph c.graph) W wt x = gval c.innerGraph W wt x := by
  refine gval_iso c.innerGraph (apexFreeGraph c.graph) (Equiv.refl _) (innerEdgeEquiv hE)
    (fun e => ?_) (fun e => ?_) W wt wt (fun _ _ => rfl) x
  · apply Option.some_injective
    simp only [apexFreeGraph, ApexCut.some_unwrap, innerEdgeEquiv, Equiv.coe_fn_mk]
    rw [graph_src_inner hE]
    cases c.innerGraph.src e <;> rfl
  · apply Option.some_injective
    simp only [apexFreeGraph, ApexCut.some_unwrap, innerEdgeEquiv, Equiv.coe_fn_mk]
    rw [graph_dst_inner hE]
    cases c.innerGraph.dst e <;> rfl

end Cand

end SymPlGH.Decision.Negative
