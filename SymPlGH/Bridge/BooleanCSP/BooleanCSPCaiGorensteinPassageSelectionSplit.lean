module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageMatching

/-!
# Splitting selected passage edges from local signed-cell edges

The passage graph's edge type is a disjoint sum. Reindexing selected
edge sets separates a global segment choice from the choices made
inside the fixed seven-edge crossover cells. This identity retains
zero-weight segments and all external deletion words.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- A selected passage-edge set decomposes uniquely into its segment
edges and its signed-cell edges. -/
theorem passageSelection_sum_split {K : Type} [AddCommMonoid K]
    (f : Finset (PassageEdge boundary) → K) :
    letI := Fintype.ofFinite (PassageEdge boundary)
    letI := Fintype.ofFinite (PassageSegment boundary)
    letI := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
    ∑ selected : Finset (PassageEdge boundary), f selected =
      ∑ segments : Finset (PassageSegment boundary),
        ∑ cells : Finset (BoundaryCrossing n × Fin 7),
          f (segments.disjSum cells) := by
  let := Fintype.ofFinite (PassageEdge boundary)
  let := Fintype.ofFinite (PassageSegment boundary)
  let := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
  calc
    _ = ∑ pair : Finset (PassageSegment boundary) ×
          Finset (BoundaryCrossing n × Fin 7),
          f (pair.1.disjSum pair.2) := by
        apply Fintype.sum_equiv (Finset.sumEquiv.toEquiv)
        intro selected
        change f selected =
          f (Finset.sumEquiv.symm (Finset.sumEquiv selected))
        rw [OrderIso.symm_apply_apply]
    _ = _ := Fintype.sum_prod_type _

/-- The product of all selected passage weights separates into the
original first-segment matrix factors and fixed crossover factors. -/
theorem passageWeight_disjSum {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K)
    (segments : Finset (PassageSegment boundary))
    (cells : Finset (BoundaryCrossing n × Fin 7)) :
    ∏ edge ∈ segments.disjSum cells,
      boundary.passageWeight matrix edge =
        (∏ segment ∈ segments,
          if segment.2.val = 0 then
            matrix segment.1.val.1 segment.1.val.2 else 1) *
        (∏ cell ∈ cells,
          (caiGorensteinCrossoverGraph K).weight cell.2) := by
  exact Finset.prod_disjSum segments cells (boundary.passageWeight matrix)

/-- Exact typed finite-sum form of the numbered matchgate signature,
with the global segment choice and all local cell choices separated. -/
theorem numberedPassageGraph_signature_eq_splitSum {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K) (word : Fin n → Fin 2) :
    letI := Fintype.ofFinite (PassageSegment boundary)
    letI := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
    (boundary.numberedPassageGraph matrix).signature word =
      ∑ segments : Finset (PassageSegment boundary),
        ∑ cells : Finset (BoundaryCrossing n × Fin 7),
          if boundary.PassagePerfect word (segments.disjSum cells) then
            (∏ segment ∈ segments,
              if segment.2.val = 0 then
                matrix segment.1.val.1 segment.1.val.2 else 1) *
            (∏ cell ∈ cells,
              (caiGorensteinCrossoverGraph K).weight cell.2)
          else 0 := by
  let := Fintype.ofFinite (PassageSegment boundary)
  let := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
  rw [boundary.numberedPassageGraph_signature_eq_passageSum]
  rw [passageSelection_sum_split boundary]
  simp only [passageWeight_disjSum boundary]

end

end SymPlGH.Bridge.CaiGorenstein
