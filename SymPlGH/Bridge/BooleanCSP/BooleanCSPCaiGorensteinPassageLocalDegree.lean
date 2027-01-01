module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCellFiber
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageIncidence

/-!
# Local degree at a signed passage crossing

The single passage segment meeting a crossover port contributes one
to its degree exactly when selected. The remaining degree is the local
seven-edge cell degree at that site. These facts include parallel
edges and do not depend on any matrix weight.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped Classical
noncomputable section

private theorem filter_disjSum {α β : Type} [DecidableEq α] [DecidableEq β]
    (left : Finset α) (right : Finset β) (p : α ⊕ β → Prop) [DecidablePred p] :
    (left.disjSum right).filter p =
      (left.filter (fun x => p (.inl x))).disjSum
        (right.filter (fun x => p (.inr x))) := by
  ext x
  cases x <;> simp

private theorem card_filter_eq_target {α : Type} [DecidableEq α]
    (selected : Finset α) (target : α) (p : α → Prop) [DecidablePred p]
    (unique : ∀ x, p x ↔ x = target) :
    (selected.filter p).card = if target ∈ selected then 1 else 0 := by
  have set_eq : selected.filter p =
      if target ∈ selected then {target} else ∅ := by
    ext x
    by_cases htarget : target ∈ selected
    · rw [ite_eq_left htarget]
      simp only [Finset.mem_filter, Finset.mem_singleton, unique]
      constructor
      · exact And.right
      · intro equal
        subst x
        exact ⟨htarget, rfl⟩
    · rw [ite_eq_right htarget]
      simp only [Finset.mem_filter, unique]
      constructor
      · rintro ⟨member, equal⟩
        exact False.elim (htarget (equal ▸ member))
      · intro impossible
        simp at impossible
  rw [set_eq]
  split_ifs <;> simp

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- A selected segment deletes its adjacent cell port from the local
matching problem, since that port is already matched by the segment. -/
def crossingDeletionWord
    (segments : Finset (PassageSegment boundary))
    (site : BoundaryCrossing n) (port : Fin 4) : Fin 2 :=
  if boundary.crossingPortSegment site port ∈ segments then 1 else 0

/-- The local signed crossover table can be nonzero only when the
selected segment status is constant along each of the two passages. -/
def PassageSegmentConsistent
    (segments : Finset (PassageSegment boundary)) : Prop :=
  ∀ site : BoundaryCrossing n,
    crossingDeletionWord boundary segments site 0 =
      crossingDeletionWord boundary segments site 2 ∧
    crossingDeletionWord boundary segments site 1 =
      crossingDeletionWord boundary segments site 3

/-- The segment contribution to a crossing port is its one indexed
arrival or departure segment. -/
theorem crossingPort_segmentDegree
    (segments : Finset (PassageSegment boundary))
    (site : BoundaryCrossing n) (port : Fin 4) :
    (segments.filter (fun segment =>
      boundary.passageGraph.src (.inl segment) = .inr (site, .inl port) ∨
      boundary.passageGraph.dst (.inl segment) = .inr (site, .inl port))).card =
        if boundary.crossingPortSegment site port ∈ segments then 1 else 0 := by
  apply card_filter_eq_target
  intro segment
  exact boundary.segment_incident_crossingPort_iff segment site port

private theorem crossingCell_incident_iff
    (entry : BoundaryCrossing n × Fin 7)
    (site : BoundaryCrossing n) (vertex : Fin 4 ⊕ Fin 2) :
    (boundary.passageGraph.src (.inr entry) = .inr (site, vertex) ∨
      boundary.passageGraph.dst (.inr entry) = .inr (site, vertex)) ↔
        entry.1 = site ∧
          ((caiGorensteinCrossoverGraph ℚ).source entry.2 = vertex ∨
            (caiGorensteinCrossoverGraph ℚ).target entry.2 = vertex) := by
  rcases entry with ⟨entrySite, edge⟩
  simp only [ParabolicBoundary.passageGraph,
    Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq]
  tauto

/-- At any cell vertex, the global cell-edge degree counts only selected
edges from that crossing's own seven-edge gadget. -/
theorem crossingCell_vertexDegree
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (site : BoundaryCrossing n) (vertex : Fin 4 ⊕ Fin 2) :
    (cells.filter (fun entry =>
      boundary.passageGraph.src (.inr entry) = .inr (site, vertex) ∨
      boundary.passageGraph.dst (.inr entry) = .inr (site, vertex))).card =
    ((crossingCellFiber cells site).filter (fun edge =>
      (caiGorensteinCrossoverGraph ℚ).source edge = vertex ∨
      (caiGorensteinCrossoverGraph ℚ).target edge = vertex)).card := by
  classical
  let localEdges := (crossingCellFiber cells site).filter (fun edge =>
      (caiGorensteinCrossoverGraph ℚ).source edge = vertex ∨
      (caiGorensteinCrossoverGraph ℚ).target edge = vertex)
  have set_eq :
      cells.filter (fun entry =>
        boundary.passageGraph.src (.inr entry) = .inr (site, vertex) ∨
        boundary.passageGraph.dst (.inr entry) = .inr (site, vertex)) =
        localEdges.image (fun edge => (site, edge)) := by
    ext entry
    rcases entry with ⟨entrySite, edge⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    rw [crossingCell_incident_iff boundary]
    constructor
    · rintro ⟨member, ⟨same, incident⟩⟩
      change entrySite = site at same
      subst entrySite
      exact ⟨edge,
        Finset.mem_filter.mpr ⟨(crossingCellFiber_mem cells site edge).mpr member, incident⟩,
        rfl⟩
    · rintro ⟨localEdge, member, same⟩
      obtain ⟨cellMember, incident⟩ := Finset.mem_filter.mp member
      have siteEq : site = entrySite := congrArg Prod.fst same
      have edgeEq : localEdge = edge := congrArg Prod.snd same
      subst entrySite
      subst edge
      exact ⟨(crossingCellFiber_mem cells site localEdge).mp cellMember,
        ⟨rfl, incident⟩⟩
  rw [set_eq]
  exact Finset.card_image_of_injective localEdges
    (fun first second same => congrArg Prod.snd same)

/-- The port instance of the cell-degree formula. -/
theorem crossingPort_cellDegree
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (site : BoundaryCrossing n) (port : Fin 4) :
    (cells.filter (fun entry =>
      boundary.passageGraph.src (.inr entry) = .inr (site, .inl port) ∨
      boundary.passageGraph.dst (.inr entry) = .inr (site, .inl port))).card =
    ((crossingCellFiber cells site).filter (fun edge =>
      (caiGorensteinCrossoverGraph ℚ).source edge = .inl port ∨
      (caiGorensteinCrossoverGraph ℚ).target edge = .inl port)).card :=
  crossingCell_vertexDegree boundary cells site (.inl port)

/-- Exact degree decomposition at one exposed cell port. The passage
segment's contribution is a Boolean count, while the remaining term
is the actual local seven-edge degree. -/
theorem crossingPort_passageDegree_disjSum
    (segments : Finset (PassageSegment boundary))
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (site : BoundaryCrossing n) (port : Fin 4) :
    boundary.passageDegree (segments.disjSum cells) (.inr (site, .inl port)) =
      (if boundary.crossingPortSegment site port ∈ segments then 1 else 0) +
      ((crossingCellFiber cells site).filter (fun edge =>
        (caiGorensteinCrossoverGraph ℚ).source edge = .inl port ∨
        (caiGorensteinCrossoverGraph ℚ).target edge = .inl port)).card := by
  unfold ParabolicBoundary.passageDegree
  rw [filter_disjSum, Finset.card_disjSum,
    crossingPort_segmentDegree boundary, crossingPort_cellDegree boundary]

/-- No passage segment touches either internal vertex of a crossover cell. -/
theorem crossingInterior_segmentDegree_zero
    (segments : Finset (PassageSegment boundary))
    (site : BoundaryCrossing n) (vertex : Fin 2) :
    (segments.filter (fun segment =>
      boundary.passageGraph.src (.inl segment) = .inr (site, .inr vertex) ∨
      boundary.passageGraph.dst (.inl segment) = .inr (site, .inr vertex))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro segment _ incident
  exact boundary.segment_not_incident_crossoverInterior segment site vertex incident

/-- Internal crossover vertices have exactly their local seven-edge
degree in the entire selected passage graph. -/
theorem crossingInterior_passageDegree_disjSum
    (segments : Finset (PassageSegment boundary))
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (site : BoundaryCrossing n) (vertex : Fin 2) :
    boundary.passageDegree (segments.disjSum cells) (.inr (site, .inr vertex)) =
      ((crossingCellFiber cells site).filter (fun edge =>
        (caiGorensteinCrossoverGraph ℚ).source edge = .inr vertex ∨
        (caiGorensteinCrossoverGraph ℚ).target edge = .inr vertex)).card := by
  unfold ParabolicBoundary.passageDegree
  rw [filter_disjSum, Finset.card_disjSum,
    crossingInterior_segmentDegree_zero boundary,
    crossingCell_vertexDegree boundary, zero_add]

private theorem crossingCell_degree_field_independent {K : Type} [Field K]
    (chosen : Finset (Fin 7)) (vertex : Fin 4 ⊕ Fin 2) :
    (chosen.filter (fun edge =>
      (caiGorensteinCrossoverGraph K).source edge = vertex ∨
      (caiGorensteinCrossoverGraph K).target edge = vertex)).card =
    (chosen.filter (fun edge =>
      (caiGorensteinCrossoverGraph ℚ).source edge = vertex ∨
      (caiGorensteinCrossoverGraph ℚ).target edge = vertex)).card := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro edge _
  rfl

/-- The global degree-one condition at one complete crossover cell is
exactly the local signed gadget matching condition for the ports not
already occupied by selected passage segments. -/
theorem crossingCell_localPerfect_iff {K : Type} [Field K]
    (segments : Finset (PassageSegment boundary))
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (site : BoundaryCrossing n) :
    (caiGorensteinCrossoverGraph K).IsPerfectMatching
        (crossingDeletionWord boundary segments site)
        (crossingCellFiber cells site) ↔
      ∀ vertex : Fin 4 ⊕ Fin 2,
        boundary.passageDegree (segments.disjSum cells) (.inr (site, vertex)) = 1 := by
  rw [OrderedOpenWeightedGraph.isPerfectMatching_iff_degree]
  constructor
  · intro localDegree vertex
    cases vertex with
    | inl port =>
        have degree := localDegree (.inl port)
        rw [crossingCell_degree_field_independent] at degree
        simp only [OrderedOpenWeightedGraph.active] at degree
        rw [crossingPort_passageDegree_disjSum boundary]
        by_cases selected : boundary.crossingPortSegment site port ∈ segments
        · simp only [crossingDeletionWord, ite_eq_left selected, one_ne_zero,
            ↓reduceIte] at degree
          simp only [ite_eq_left selected]
          omega
        · simp only [crossingDeletionWord, ite_eq_right selected, ↓reduceIte] at degree
          simp only [ite_eq_right selected]
          omega
    | inr internal =>
        have degree := localDegree (.inr internal)
        rw [crossingCell_degree_field_independent] at degree
        simp only [OrderedOpenWeightedGraph.active, ↓reduceIte] at degree
        rw [crossingInterior_passageDegree_disjSum boundary]
        exact degree
  · intro globalDegree vertex
    cases vertex with
    | inl port =>
        have degree := globalDegree (.inl port)
        rw [crossingPort_passageDegree_disjSum boundary] at degree
        rw [crossingCell_degree_field_independent]
        simp only [OrderedOpenWeightedGraph.active]
        by_cases selected : boundary.crossingPortSegment site port ∈ segments
        · simp only [ite_eq_left selected] at degree
          simp only [crossingDeletionWord, ite_eq_left selected, one_ne_zero,
            ↓reduceIte]
          omega
        · simp only [ite_eq_right selected] at degree
          simp only [crossingDeletionWord, ite_eq_right selected, ↓reduceIte]
          omega
    | inr internal =>
        have degree := globalDegree (.inr internal)
        rw [crossingInterior_passageDegree_disjSum boundary] at degree
        rw [crossingCell_degree_field_independent]
        simp only [OrderedOpenWeightedGraph.active, ↓reduceIte]
        exact degree

/-- Crossover-cell edges are internal. The degree of an original
boundary port counts only selected passage segments. -/
theorem external_passageDegree_disjSum
    (segments : Finset (PassageSegment boundary))
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (port : Fin n) :
    boundary.passageDegree (segments.disjSum cells) (.inl port) =
      (segments.filter (fun segment =>
        boundary.segmentSource segment = .inl port ∨
        boundary.segmentTarget segment = .inl port)).card := by
  unfold ParabolicBoundary.passageDegree
  rw [filter_disjSum, Finset.card_disjSum]
  have noCell :
      (cells.filter (fun entry =>
        boundary.passageGraph.src (.inr entry) = .inl port ∨
        boundary.passageGraph.dst (.inr entry) = .inl port)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro entry _ incident
    simp only [ParabolicBoundary.passageGraph, Sum.elim_inr,
      Sum.inr_ne_inl, or_self] at incident
  rw [noCell, Nat.add_zero]
  rfl

end
end SymPlGH.Bridge.CaiGorenstein
