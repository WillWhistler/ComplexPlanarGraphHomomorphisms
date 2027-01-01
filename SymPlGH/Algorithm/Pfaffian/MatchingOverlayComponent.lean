module

public import SymPlGH.Algorithm.Pfaffian.MatchingOverlayDegree

@[expose] public section

attribute [local simp] Function.swap

/-!
# The other endpoint of a matching overlay component

The component of a degree-one vertex has one other degree-one
vertex. All labelled edge occurrences stay in the component count.
-/

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V]

private theorem matchingOverlayComponent_degreeOne_card
    (source target : E → V) (selected : Finset E)
    (distinct : ∀ edge ∈ selected, source edge ≠ target edge)
    (component : (matchingOverlayShadow source target selected distinct).ConnectedComponent)
    (degrees : ∀ vertex ∈ component, matchingOverlayDegree source target selected vertex = 1 ∨
      matchingOverlayDegree source target selected vertex = 2) :
    let endpoints := Finset.univ.filter fun vertex =>
      vertex ∈ component ∧ matchingOverlayDegree source target selected vertex = 1
    endpoints.card = 0 ∨ endpoints.card = 2 := by
  let : Fintype component := Fintype.ofFinite _
  let inner := selected.filter fun edge => source edge ∈ component
  obtain ⟨base, base_mem⟩ := component.nonempty_supp
  let origin : component := ⟨base, base_mem⟩
  let innerSource (edge : E) : component :=
    if h : source edge ∈ component then ⟨source edge, h⟩ else origin
  let innerTarget (edge : E) : component :=
    if h : target edge ∈ component then ⟨target edge, h⟩ else origin
  have endpoints_mem (edge : E) (member : edge ∈ selected) :
      source edge ∈ component ↔ target edge ∈ component :=
    component.mem_supp_congr_adj ⟨edge, member, Or.inl ⟨rfl, rfl⟩⟩
  have ends (edge : E) (member : edge ∈ inner) :
      (innerSource edge).val = source edge ∧ (innerTarget edge).val = target edge := by
    obtain ⟨picked, inComponent⟩ := Finset.mem_filter.mp member
    simp [innerSource, innerTarget, inComponent, (endpoints_mem edge picked).mp inComponent]
  have innerDistinct (edge : E) (member : edge ∈ inner) : innerSource edge ≠ innerTarget edge := by
    intro equal
    have h := congrArg (fun vertex : component => vertex.val) equal
    rw [(ends edge member).1, (ends edge member).2] at h
    exact distinct edge (Finset.mem_filter.mp member).1 h
  have graph :
      matchingOverlayShadow innerSource innerTarget inner innerDistinct = component.toSimpleGraph := by
    ext first_vertex second_vertex
    change (∃ edge ∈ inner, (innerSource edge = first_vertex ∧ innerTarget edge = second_vertex) ∨
      (innerSource edge = second_vertex ∧ innerTarget edge = first_vertex)) ↔
      ∃ edge ∈ selected, (source edge = first_vertex.val ∧ target edge = second_vertex.val) ∨
        (source edge = second_vertex.val ∧ target edge = first_vertex.val)
    constructor
    · rintro ⟨edge, member, first | second⟩
      · exact ⟨edge, (Finset.mem_filter.mp member).1, Or.inl
          ⟨(ends edge member).1.symm.trans (congrArg Subtype.val first.1),
            (ends edge member).2.symm.trans (congrArg Subtype.val first.2)⟩⟩
      · exact ⟨edge, (Finset.mem_filter.mp member).1, Or.inr
          ⟨(ends edge member).1.symm.trans (congrArg Subtype.val second.1),
            (ends edge member).2.symm.trans (congrArg Subtype.val second.2)⟩⟩
    · rintro ⟨edge, member, first | second⟩
      · have picked : edge ∈ inner := Finset.mem_filter.mpr ⟨member, first.1 ▸ first_vertex.property⟩
        exact ⟨edge, picked, Or.inl ⟨Subtype.ext ((ends edge picked).1.trans first.1),
          Subtype.ext ((ends edge picked).2.trans first.2)⟩⟩
      · have picked : edge ∈ inner := Finset.mem_filter.mpr ⟨member, second.1 ▸ second_vertex.property⟩
        exact ⟨edge, picked, Or.inr ⟨Subtype.ext ((ends edge picked).1.trans second.1),
          Subtype.ext ((ends edge picked).2.trans second.2)⟩⟩
  have degree (vertex : component) :
      matchingOverlayDegree innerSource innerTarget inner vertex =
        matchingOverlayDegree source target selected vertex.val := by
    unfold matchingOverlayDegree
    congr 1
    ext edge
    constructor
    · intro hit
      obtain ⟨picked, h | h⟩ := Finset.mem_filter.mp hit
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp picked).1, Or.inl
          ((ends edge picked).1.symm.trans (congrArg Subtype.val h))⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp picked).1, Or.inr
          ((ends edge picked).2.symm.trans (congrArg Subtype.val h))⟩
    · intro hit
      obtain ⟨picked, h | h⟩ := Finset.mem_filter.mp hit
      · have member : edge ∈ inner := Finset.mem_filter.mpr ⟨picked, h ▸ vertex.property⟩
        exact Finset.mem_filter.mpr ⟨member, Or.inl (Subtype.ext ((ends edge member).1.trans h))⟩
      · have member : edge ∈ inner := Finset.mem_filter.mpr
          ⟨picked, (endpoints_mem edge picked).mpr (h ▸ vertex.property)⟩
        exact Finset.mem_filter.mpr ⟨member, Or.inr (Subtype.ext ((ends edge member).2.trans h))⟩
  have connected : (matchingOverlayShadow innerSource innerTarget inner innerDistinct).Connected := by
    rw [graph]
    exact component.connected_toSimpleGraph
  let vertices := Finset.univ.filter fun vertex : component =>
    matchingOverlayDegree innerSource innerTarget inner vertex = 1
  have card := matchingOverlay_degreeOne_card innerSource innerTarget inner innerDistinct connected
    (fun vertex => by rw [degree]; exact degrees vertex.val vertex.property)
  change vertices.card = 0 ∨ vertices.card = 2 at card
  have exactEndpoints : vertices.map ⟨Subtype.val, Subtype.val_injective⟩ =
      Finset.univ.filter (fun vertex =>
        vertex ∈ component ∧ matchingOverlayDegree source target selected vertex = 1) := by
    ext vertex
    constructor
    · intro mem
      obtain ⟨innerVertex, picked, rfl⟩ := Finset.mem_map.mp mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, innerVertex.property,
        (degree innerVertex).symm.trans (Finset.mem_filter.mp picked).2⟩
    · intro mem
      obtain ⟨_, inside, one⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_map.mpr ⟨⟨vertex, inside⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (degree _).trans one⟩, rfl⟩
  dsimp only
  rw [← exactEndpoints, Finset.card_map]
  exact card

/-- A connected component containing a degree-one vertex has a unique
other degree-one vertex whenever the labelled degrees are at most two. -/
theorem matchingOverlay_existsUnique_otherEndpoint
    (source target : E → V) (selected : Finset E)
    (distinct : ∀ edge ∈ selected, source edge ≠ target edge)
    (atMostTwo : ∀ vertex, matchingOverlayDegree source target selected vertex ≤ 2)
    (component : (matchingOverlayShadow source target selected distinct).ConnectedComponent)
    (first : V) (inComponent : first ∈ component)
    (firstDegree : matchingOverlayDegree source target selected first = 1) :
    ∃! second, second ≠ first ∧ second ∈ component ∧
      matchingOverlayDegree source target selected second = 1 := by
  let G := matchingOverlayShadow source target selected distinct
  have localDegree (vertex : V) (inside : vertex ∈ component) :
      matchingOverlayDegree source target selected vertex = 1 ∨
        matchingOverlayDegree source target selected vertex = 2 := by
    by_cases equal : vertex = first
    · left
      exact equal.symm ▸ firstDegree
    have neighbor : ∃ next, G.Adj vertex next := by
      have walk : G.Walk vertex first := (component.reachable_of_mem_supp inside inComponent).some
      cases walk with
      | nil => exact False.elim (equal rfl)
      | cons adj _ => exact ⟨_, adj⟩
    obtain ⟨next, edge, member, h | h⟩ := neighbor
    · have positive : 0 < matchingOverlayDegree source target selected vertex :=
        Finset.card_pos.mpr ⟨edge, Finset.mem_filter.mpr ⟨member, Or.inl h.1⟩⟩
      have bound := atMostTwo vertex
      omega
    · have positive : 0 < matchingOverlayDegree source target selected vertex :=
        Finset.card_pos.mpr ⟨edge, Finset.mem_filter.mpr ⟨member, Or.inr h.2⟩⟩
      have bound := atMostTwo vertex
      omega
  let endpoints := Finset.univ.filter fun vertex =>
    vertex ∈ component ∧ matchingOverlayDegree source target selected vertex = 1
  have firstEndpoint : first ∈ endpoints := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, inComponent, firstDegree⟩
  have card : endpoints.card = 2 := by
    have counts := matchingOverlayComponent_degreeOne_card source target selected distinct component localDegree
    have pos : 0 < endpoints.card := Finset.card_pos.mpr ⟨first, firstEndpoint⟩
    exact counts.resolve_left (Nat.ne_of_gt pos)
  have remaining : (endpoints.erase first).card = 1 := by
    rw [Finset.card_erase_of_mem firstEndpoint, card]
  simpa [endpoints] using (Finset.card_eq_one_iff_existsUnique.mp remaining)

end

end SymPlGH.Algorithm.Pfaffian
