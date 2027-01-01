module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchingOverlay

/-!
# Exchanging two matchings inside an overlay component

The switched selections retain all uncoloured occurrences. Each
vertex in the component acquires the previous coverage of the other
layer. The product of the two matching weights stays the same.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open scoped Classical BigOperators

noncomputable section

variable {K : Type*} {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

def switchMatchingComponent (component : Set (Fin n ⊕ Fin m))
    (first second : Finset (Fin e)) : Finset (Fin e) :=
  (first.filter fun row => graph.source row ∉ component) ∪
    second.filter fun row => graph.source row ∈ component

theorem switchMatchingComponent_union (component : Set (Fin n ⊕ Fin m))
    (first second : Finset (Fin e)) :
    graph.switchMatchingComponent component first second ∪
        graph.switchMatchingComponent component second first =
      first ∪ second := by
  ext row
  by_cases h : graph.source row ∈ component <;>
    simp [switchMatchingComponent, h, or_comm]

theorem switchMatchingComponent_twice (component : Set (Fin n ⊕ Fin m))
    (first second : Finset (Fin e)) :
    graph.switchMatchingComponent component
      (graph.switchMatchingComponent component first second)
      (graph.switchMatchingComponent component second first) = first := by
  ext row
  by_cases h : graph.source row ∈ component <;> simp [switchMatchingComponent, h]

theorem switchMatchingComponent_overlayGraph (component : Set (Fin n ⊕ Fin m))
    (first second : Finset (Fin e)) :
    graph.matchingOverlayGraph (graph.switchMatchingComponent component first second)
        (graph.switchMatchingComponent component second first) =
      graph.matchingOverlayGraph first second := by
  ext u v
  rw [graph.matchingOverlayGraph_adj_iff, graph.matchingOverlayGraph_adj_iff,
    graph.switchMatchingComponent_union]

theorem matchingOverlayComponent_endpoint_mem_iff (first second : Finset (Fin e))
    (component : (graph.matchingOverlayGraph first second).ConnectedComponent)
    (row : Fin e) (picked : row ∈ first ∪ second) :
    graph.source row ∈ component ↔ graph.target row ∈ component :=
  component.mem_supp_congr_adj ((graph.matchingOverlayGraph_adj_iff first second _ _).mpr
    ⟨row, picked, Or.inl ⟨rfl, rfl⟩⟩)

theorem switchMatchingComponent_product [CommMonoid K]
    (component : Set (Fin n ⊕ Fin m)) (first second : Finset (Fin e)) :
    (∏ row ∈ graph.switchMatchingComponent component first second, graph.weight row) *
      (∏ row ∈ graph.switchMatchingComponent component second first, graph.weight row) =
      (∏ row ∈ first, graph.weight row) * ∏ row ∈ second, graph.weight row := by
  let inside (row : Fin e) : Prop := graph.source row ∈ component
  have disjoint (a b : Finset (Fin e)) :
      Disjoint (a.filter fun row => ¬inside row) (b.filter inside) := by
    apply Finset.disjoint_left.mpr
    intro row ha hb
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  unfold switchMatchingComponent
  rw [Finset.prod_union (disjoint first second), Finset.prod_union (disjoint second first)]
  calc
    _ = ((∏ row ∈ first.filter inside, graph.weight row) *
          ∏ row ∈ first.filter (fun row => ¬inside row), graph.weight row) *
        ((∏ row ∈ second.filter inside, graph.weight row) *
          ∏ row ∈ second.filter (fun row => ¬inside row), graph.weight row) := by
      dsimp only [inside]
      ac_rfl
    _ = _ := by rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_filter_mul_prod_filter_not]

theorem switchMatchingComponent_isPerfectMatching
    (oldFirst oldSecond newFirst : Fin n → Fin 2)
    (first second : Finset (Fin e))
    (perfectFirst : graph.IsPerfectMatching oldFirst first)
    (perfectSecond : graph.IsPerfectMatching oldSecond second)
    (component : Set (Fin n ⊕ Fin m))
    (closed : ∀ row ∈ first ∪ second, graph.source row ∈ component ↔ graph.target row ∈ component)
    (active : ∀ vertex, graph.active newFirst vertex ↔
      if vertex ∈ component then graph.active oldSecond vertex else graph.active oldFirst vertex) :
    graph.IsPerfectMatching newFirst (graph.switchMatchingComponent component first second) := by
  have oldEnds (row : Fin e) (picked : row ∈ first ∪ second)
      (vertex : Fin n ⊕ Fin m) (hit : graph.source row = vertex ∨ graph.target row = vertex) :
      graph.source row ∈ component ↔ vertex ∈ component := by
    rcases hit with h | h
    · rw [h]
    · rw [← h]
      exact closed row picked
  constructor
  · intro row picked
    rcases Finset.mem_union.mp picked with outside | inside
    · obtain ⟨inFirst, notSource⟩ := Finset.mem_filter.mp outside
      have notTarget : graph.target row ∉ component :=
        fun h => notSource ((closed row (Finset.mem_union_left _ inFirst)).mpr h)
      have ends := perfectFirst.1 row inFirst
      exact ⟨(active _).mpr (by simpa [notSource] using ends.1),
        (active _).mpr (by simpa [notTarget] using ends.2)⟩
    · obtain ⟨inSecond, sourceInside⟩ := Finset.mem_filter.mp inside
      have targetInside := (closed row (Finset.mem_union_right _ inSecond)).mp sourceInside
      have ends := perfectSecond.1 row inSecond
      exact ⟨(active _).mpr (by simpa [sourceInside] using ends.1),
        (active _).mpr (by simpa [targetInside] using ends.2)⟩
  · intro vertex activeNew
    let hit (row : Fin e) : Prop := graph.source row = vertex ∨ graph.target row = vertex
    have incidence :
        (graph.switchMatchingComponent component first second).filter hit =
          if vertex ∈ component then second.filter hit else first.filter hit := by
      ext row
      by_cases picked : row ∈ first ∪ second
      · by_cases touches : hit row
        · have layer := oldEnds row picked vertex touches
          by_cases hv : vertex ∈ component <;> simp [switchMatchingComponent, touches, layer, hv]
        · by_cases hv : vertex ∈ component <;> simp [touches, hv]
      · have notFirst : row ∉ first := fun h => picked (Finset.mem_union_left _ h)
        have notSecond : row ∉ second := fun h => picked (Finset.mem_union_right _ h)
        by_cases hv : vertex ∈ component <;> simp [switchMatchingComponent, notFirst, notSecond, hv]
    change ((graph.switchMatchingComponent component first second).filter hit).card = 1
    rw [incidence]
    by_cases hv : vertex ∈ component
    · rw [ite_eq_left hv]
      exact perfectSecond.2 vertex (by simpa [hv] using (active vertex).mp activeNew)
    · rw [ite_eq_right hv]
      exact perfectFirst.2 vertex (by simpa [hv] using (active vertex).mp activeNew)

end

end SymPlGH.Bridge.OrderedOpenWeightedGraph
