module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageLocalDegree

/-!
# Regrouping signed passage matchings

The external degree condition depends only on selected passage
segments. The six degree conditions at each crossing are exactly one
local signed crossover matching. This separates the global matching
predicate into independent finite local choices.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- The original boundary vertices are covered by the selected
passage segments exactly according to the deletion word. -/
def ExternalPassagePerfect
    (word : Fin n → Fin 2)
    (segments : Finset (PassageSegment boundary)) : Prop :=
  ∀ port : Fin n,
    (segments.filter (fun segment =>
      boundary.segmentSource segment = .inl port ∨
      boundary.segmentTarget segment = .inl port)).card =
        if word port = 0 then 1 else 0

/-- A global passage matching is an external segment condition plus
one independent seven-edge matching at every signed crossover. -/
theorem passagePerfect_disjSum_iff {K : Type} [Field K]
    (word : Fin n → Fin 2)
    (segments : Finset (PassageSegment boundary))
    (cells : Finset (BoundaryCrossing n × Fin 7)) :
    boundary.PassagePerfect word (segments.disjSum cells) ↔
      ExternalPassagePerfect boundary word segments ∧
      ∀ site : BoundaryCrossing n,
        (caiGorensteinCrossoverGraph K).IsPerfectMatching
          (crossingDeletionWord boundary segments site)
          (crossingCellFiber cells site) := by
  constructor
  · intro perfect
    constructor
    · intro port
      have degree := perfect (.inl port)
      rw [external_passageDegree_disjSum boundary] at degree
      by_cases keep : word port = 0 <;>
        simpa [passageActive, keep] using degree
    · intro site
      apply (crossingCell_localPerfect_iff boundary segments cells site).2
      intro vertex
      have degree := perfect (.inr (site, vertex))
      simpa only [passageActive, ↓reduceIte] using degree
  · rintro ⟨external, localMatch⟩ vertex
    cases vertex with
    | inl port =>
        rw [external_passageDegree_disjSum boundary]
        by_cases keep : word port = 0 <;>
          simpa [passageActive, keep] using external port
    | inr entry =>
        rcases entry with ⟨site, localVertex⟩
        have degree := (crossingCell_localPerfect_iff boundary segments cells site).1
          (localMatch site) localVertex
        simpa only [passageActive, ↓reduceIte] using degree

private theorem ite_forall_product {ι K : Type} [Fintype ι] [DecidableEq ι]
    [Field K] (accept : ι → Prop) (weight : ι → K) :
    (if ∀ index, accept index then ∏ index, weight index else 0) =
      ∏ index, if accept index then weight index else 0 := by
  classical
  by_cases all : ∀ index, accept index
  · simp [all]
  · obtain ⟨index, absent⟩ := not_forall.mp all
    have zero : (∏ i, if accept i then weight i else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ index) (by simp [absent])
    simp [all, zero]

/-- Once the selected passage segments are fixed, summing all cell
edge choices under their local matching tests is exactly the product
of the seven-edge crossover signatures. -/
theorem passageCell_sum_of_localPerfect {K : Type} [Field K]
    (segments : Finset (PassageSegment boundary)) :
    letI := Fintype.ofFinite (BoundaryCrossing n)
    letI := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
    (∑ cells : Finset (BoundaryCrossing n × Fin 7),
      if ∀ site : BoundaryCrossing n,
          (caiGorensteinCrossoverGraph K).IsPerfectMatching
            (crossingDeletionWord boundary segments site)
            (crossingCellFiber cells site) then
        ∏ cell ∈ cells, (caiGorensteinCrossoverGraph K).weight cell.2
      else 0) =
      ∏ site : BoundaryCrossing n,
        (caiGorensteinCrossoverGraph K).signature
          (crossingDeletionWord boundary segments site) := by
  let := Fintype.ofFinite (BoundaryCrossing n)
  let := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
  calc
    _ = ∑ cells : Finset (BoundaryCrossing n × Fin 7),
      ∏ site : BoundaryCrossing n,
        (if (caiGorensteinCrossoverGraph K).IsPerfectMatching
            (crossingDeletionWord boundary segments site)
            (crossingCellFiber cells site) then
          ∏ edge ∈ crossingCellFiber cells site,
            (caiGorensteinCrossoverGraph K).weight edge else 0) := by
      apply Finset.sum_congr rfl
      intro cells _
      rw [crossingCell_weightProduct (caiGorensteinCrossoverGraph K).weight cells]
      exact ite_forall_product
        (fun site => (caiGorensteinCrossoverGraph K).IsPerfectMatching
          (crossingDeletionWord boundary segments site)
          (crossingCellFiber cells site))
        (fun site => ∏ edge ∈ crossingCellFiber cells site,
          (caiGorensteinCrossoverGraph K).weight edge)
    _ = _ := crossingCell_sum_signature
      (fun site => crossingDeletionWord boundary segments site)

/-- The inner global matching sum, for a fixed segment set, is zero
unless the external ports have the prescribed degrees. Otherwise it
is the segment weight times the product of signed local signatures. -/
theorem passageCell_innerSum {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K) (word : Fin n → Fin 2)
    (segments : Finset (PassageSegment boundary)) :
    letI := Fintype.ofFinite (BoundaryCrossing n)
    letI := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
    (∑ cells : Finset (BoundaryCrossing n × Fin 7),
      if boundary.PassagePerfect word (segments.disjSum cells) then
        (∏ segment ∈ segments,
          if segment.2.val = 0 then
            matrix segment.1.val.1 segment.1.val.2 else 1) *
        (∏ cell ∈ cells, (caiGorensteinCrossoverGraph K).weight cell.2)
      else 0) =
      if ExternalPassagePerfect boundary word segments then
        (∏ segment ∈ segments,
          if segment.2.val = 0 then
            matrix segment.1.val.1 segment.1.val.2 else 1) *
        (∏ site : BoundaryCrossing n,
          (caiGorensteinCrossoverGraph K).signature
            (crossingDeletionWord boundary segments site))
      else 0 := by
  let := Fintype.ofFinite (BoundaryCrossing n)
  let := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
  by_cases external : ExternalPassagePerfect boundary word segments
  · simp only [ite_eq_left external]
    simp_rw [passagePerfect_disjSum_iff (K := K) boundary word segments]
    simp only [external, true_and]
    calc
      _ = (∏ segment ∈ segments,
            if segment.2.val = 0 then
              matrix segment.1.val.1 segment.1.val.2 else 1) *
          (∑ cells : Finset (BoundaryCrossing n × Fin 7),
            if ∀ site : BoundaryCrossing n,
                (caiGorensteinCrossoverGraph K).IsPerfectMatching
                  (crossingDeletionWord boundary segments site)
                  (crossingCellFiber cells site) then
              ∏ cell ∈ cells, (caiGorensteinCrossoverGraph K).weight cell.2
            else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro cells _
          split_ifs <;> simp
      _ = _ := congrArg
        (fun value : K =>
          (∏ segment ∈ segments,
            if segment.2.val = 0 then
              matrix segment.1.val.1 segment.1.val.2 else 1) * value)
        (passageCell_sum_of_localPerfect boundary segments)
  · simp only [ite_eq_right external]
    simp_rw [passagePerfect_disjSum_iff (K := K) boundary word segments]
    simp [external]

/-- Sum first over passage segments; the remaining signed-cell choices
have already been evaluated by the actual seven-edge crossover. -/
theorem numberedPassageGraph_signature_eq_segmentProduct
    {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K) (word : Fin n → Fin 2) :
    letI := Fintype.ofFinite (PassageSegment boundary)
    letI := Fintype.ofFinite (BoundaryCrossing n)
    (boundary.numberedPassageGraph matrix).signature word =
      ∑ segments : Finset (PassageSegment boundary),
        if ExternalPassagePerfect boundary word segments then
          (∏ segment ∈ segments,
            if segment.2.val = 0 then
              matrix segment.1.val.1 segment.1.val.2 else 1) *
          (∏ site : BoundaryCrossing n,
            (caiGorensteinCrossoverGraph K).signature
              (crossingDeletionWord boundary segments site))
        else 0 := by
  let := Fintype.ofFinite (PassageSegment boundary)
  let := Fintype.ofFinite (BoundaryCrossing n)
  rw [numberedPassageGraph_signature_eq_splitSum]
  apply Finset.sum_congr rfl
  intro segments _
  exact passageCell_innerSum boundary matrix word segments

/-- Incompatible segment statuses on either passage annihilate the
product of the local signed crossover signatures. -/
theorem crossingCell_signProduct_zero_of_inconsistent
    {K : Type} [Field K]
    (segments : Finset (PassageSegment boundary))
    (inconsistent : ¬ PassageSegmentConsistent boundary segments) :
    letI := Fintype.ofFinite (BoundaryCrossing n)
    (∏ site : BoundaryCrossing n,
      (caiGorensteinCrossoverGraph K).signature
        (crossingDeletionWord boundary segments site)) = 0 := by
  let := Fintype.ofFinite (BoundaryCrossing n)
  simp only [PassageSegmentConsistent] at inconsistent
  obtain ⟨site, mismatch⟩ := not_forall.mp inconsistent
  apply Finset.prod_eq_zero (Finset.mem_univ site)
  rw [caiGorensteinCrossoverGraph_signature]
  simp [mismatch]

end
end SymPlGH.Bridge.CaiGorenstein
