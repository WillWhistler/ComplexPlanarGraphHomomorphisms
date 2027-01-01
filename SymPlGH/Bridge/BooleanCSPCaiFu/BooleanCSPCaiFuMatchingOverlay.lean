module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedGraphMatchgateSpokes
public import SymPlGH.Algorithm.Pfaffian.MatchingOverlayComponent

/-!
# Labelled overlay of two graph matchings

An occurrence selected in both matchings has two copies distinguished
by its Boolean layer. The vertices covered by one layer have degree
one, while vertices covered by both have degree two.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {K : Type*} {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

def matchingLayer (layer : Bool) : Fin e ↪ Bool × Fin e where
  toFun edge := (layer, edge)
  inj' := fun _ _ h => congrArg Prod.snd h

/-- Edge occurrences in the two layers of a pair of matchings. -/
def matchingOverlayOccurrences (first second : Finset (Fin e)) : Finset (Bool × Fin e) :=
  first.map (matchingLayer false) ∪ second.map (matchingLayer true)

def matchingOverlayGraph (first second : Finset (Fin e)) : SimpleGraph (Fin n ⊕ Fin m) :=
  matchingOverlayShadow (graph.source ∘ Prod.snd) (graph.target ∘ Prod.snd)
    (matchingOverlayOccurrences first second) (fun edge _ => graph.distinct edge.2)

theorem matchingOverlayGraph_adj_iff (first second : Finset (Fin e)) (u v : Fin n ⊕ Fin m) :
    (graph.matchingOverlayGraph first second).Adj u v ↔
      ∃ edge ∈ first ∪ second, (graph.source edge = u ∧ graph.target edge = v) ∨
        (graph.source edge = v ∧ graph.target edge = u) := by
  constructor
  · rintro ⟨⟨layer, edge⟩, member, ends⟩
    refine ⟨edge, ?_, ends⟩
    rcases Finset.mem_union.mp member with left | right
    · obtain ⟨row, picked, equal⟩ := Finset.mem_map.mp left
      have same : row = edge := congrArg Prod.snd equal
      exact Finset.mem_union_left _ (same ▸ picked)
    · obtain ⟨row, picked, equal⟩ := Finset.mem_map.mp right
      have same : row = edge := congrArg Prod.snd equal
      exact Finset.mem_union_right _ (same ▸ picked)
  · rintro ⟨edge, member, ends⟩
    rcases Finset.mem_union.mp member with left | right
    · exact ⟨(false, edge), Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨edge, left, rfl⟩), ends⟩
    · exact ⟨(true, edge), Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨edge, right, rfl⟩), ends⟩

def matchingDegree (selected : Finset (Fin e)) (vertex : Fin n ⊕ Fin m) : ℕ :=
  matchingOverlayDegree graph.source graph.target selected vertex

def matchingOverlayVertexDegree (first second : Finset (Fin e)) (vertex : Fin n ⊕ Fin m) : ℕ :=
  matchingOverlayDegree (graph.source ∘ Prod.snd) (graph.target ∘ Prod.snd)
    (matchingOverlayOccurrences first second) vertex

theorem matchingOverlayVertexDegree_eq_add (first second : Finset (Fin e)) (vertex : Fin n ⊕ Fin m) :
    graph.matchingOverlayVertexDegree first second vertex =
      graph.matchingDegree first vertex + graph.matchingDegree second vertex := by
  have disjoint (first' second' : Finset (Fin e)) :
      Disjoint (first'.map (matchingLayer false)) (second'.map (matchingLayer true)) := by
    apply Finset.disjoint_left.mpr
    intro edge fromFirst fromSecond
    obtain ⟨a, _, equal⟩ := Finset.mem_map.mp fromFirst
    obtain ⟨b, _, other⟩ := Finset.mem_map.mp fromSecond
    have layer := congrArg Prod.fst (equal.trans other.symm)
    exact Bool.false_ne_true layer
  unfold matchingOverlayVertexDegree matchingOverlayOccurrences matchingDegree matchingOverlayDegree
  rw [Finset.filter_union, Finset.filter_map, Finset.filter_map, Finset.card_union_of_disjoint (disjoint _ _)]
  simp only [Finset.card_map]
  rfl

private theorem matchingDegree_eq_active (assignment : Fin n → Fin 2)
    (selected : Finset (Fin e)) (perfect : graph.IsPerfectMatching assignment selected)
    (vertex : Fin n ⊕ Fin m) :
    graph.matchingDegree selected vertex = if graph.active assignment vertex then 1 else 0 := by
  by_cases active : graph.active assignment vertex
  · rw [ite_eq_left active]
    exact perfect.2 vertex active
  · rw [ite_eq_right active]
    change (selected.filter (fun e => graph.source e = vertex ∨ graph.target e = vertex)).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro edge member
    obtain ⟨picked, h | h⟩ := Finset.mem_filter.mp member
    · exact active (h ▸ (perfect.1 edge picked).1)
    · exact active (h ▸ (perfect.1 edge picked).2)

theorem matchingOverlayVertexDegree_le_two (left right : Fin n → Fin 2)
    (first second : Finset (Fin e)) (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second) (vertex : Fin n ⊕ Fin m) :
    graph.matchingOverlayVertexDegree first second vertex ≤ 2 := by
  rw [graph.matchingOverlayVertexDegree_eq_add,
    graph.matchingDegree_eq_active left first perfectFirst,
    graph.matchingDegree_eq_active right second perfectSecond]
  split_ifs <;> decide

theorem matchingOverlayVertexDegree_one_iff (left right : Fin n → Fin 2)
    (first second : Finset (Fin e)) (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second) (vertex : Fin n ⊕ Fin m) :
    graph.matchingOverlayVertexDegree first second vertex = 1 ↔
      ∃ port, vertex = Sum.inl port ∧ left port ≠ right port := by
  rw [graph.matchingOverlayVertexDegree_eq_add,
    graph.matchingDegree_eq_active left first perfectFirst,
    graph.matchingDegree_eq_active right second perfectSecond]
  cases vertex with
  | inl port =>
      have bits : ∀ a b : Fin 2,
          (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) = (1 : ℕ) ↔ a ≠ b := by
        decide
      have mask (word : Fin n → Fin 2) :
          (if graph.active word (Sum.inl port) then (1 : ℕ) else 0) =
            if word port = 0 then 1 else 0 := by
        by_cases h : word port = 0
        · rw [ite_eq_left (show graph.active word (Sum.inl port) from h), ite_eq_left h]
        · rw [ite_eq_right (show ¬graph.active word (Sum.inl port) from h), ite_eq_right h]
      rw [mask, mask]
      rw [bits]
      constructor
      · intro different
        exact ⟨port, rfl, different⟩
      · rintro ⟨other, same, different⟩
        exact Sum.inl.inj same ▸ different
  | inr internal => simp [active]

theorem matchingOverlay_existsUnique_otherPort (left right : Fin n → Fin 2)
    (first second : Finset (Fin e)) (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second) (port : Fin n)
    (different : left port ≠ right port) :
    ∃! other, other ≠ port ∧ left other ≠ right other ∧
      (graph.matchingOverlayGraph first second).Reachable (Sum.inl port) (Sum.inl other) := by
  let G := graph.matchingOverlayGraph first second
  let C := G.connectedComponentMk (Sum.inl port)
  have root_mem : Sum.inl port ∈ C := (C.mem_supp_iff _).mpr rfl
  have degree := graph.matchingOverlayVertexDegree_one_iff left right first second perfectFirst perfectSecond
  have one : graph.matchingOverlayVertexDegree first second (Sum.inl port) = 1 :=
    (degree _).mpr ⟨port, rfl, different⟩
  have bound := graph.matchingOverlayVertexDegree_le_two left right first second perfectFirst perfectSecond
  have endpoints := matchingOverlay_existsUnique_otherEndpoint
    (graph.source ∘ Prod.snd) (graph.target ∘ Prod.snd) (matchingOverlayOccurrences first second)
    (fun edge _ => graph.distinct edge.2) bound C (Sum.inl port) root_mem one
  obtain ⟨second_vertex, ⟨notFirst, member, one⟩, unique⟩ := endpoints
  obtain ⟨other, rfl, otherDifferent⟩ := (degree second_vertex).mp one
  refine ⟨other, ⟨fun equal => notFirst (congrArg Sum.inl equal), otherDifferent, ?_⟩, ?_⟩
  · exact C.reachable_of_mem_supp root_mem member
  · rintro candidate ⟨hneq, hdiff, hpath⟩
    have candidateMember : Sum.inl candidate ∈ C :=
      (C.mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.sound hpath.symm)
    have same := unique (Sum.inl candidate) ⟨fun h => hneq (Sum.inl.inj h),
      candidateMember, (degree _).mpr ⟨candidate, rfl, hdiff⟩⟩
    exact Sum.inl.inj same

end SymPlGH.Bridge.OrderedOpenWeightedGraph
