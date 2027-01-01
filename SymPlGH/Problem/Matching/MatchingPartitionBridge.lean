module

public import SymPlGH.Problem.Matching.MatchingGraphBridge

/-!
# Matching Holant as the labelled-edge Pfaffian partition

The Boolean choice on each right edge row is equivalent to a finite set
of selected labelled edges. For loopless codes with an even number of
left vertices, the actual finite-palette Holant sum therefore equals the
normalized unsigned Pfaffian matching expansion.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- Boolean selections and subsets of the edge rows are equivalent. -/
def edgeSelectionEquiv (code : RawCode) :
    (Fin code.right.length → Fin 2) ≃
      Finset (Fin code.right.length) where
  toFun := selectedRows code
  invFun selected row := if row ∈ selected then 1 else 0
  left_inv selection := by
    funext row
    by_cases hone : selection row = 1
    · simp [selectedRows, hone]
    · have hzero : selection row = 0 := by
        by_contra hnot
        exact hone (Fin.eq_one_of_ne_zero (selection row) hnot)
      simp [selectedRows, hzero]
  right_inv selected := by
    ext row
    simp [selectedRows]

/-- The equivalence between edge selections and edge subsets sends a selection to its set of
    selected rows. -/
@[simp] theorem edgeSelectionEquiv_apply (code : RawCode)
    (selection : Fin code.right.length → Fin 2) :
    edgeSelectionEquiv code selection = selectedRows code selection := rfl

/-- The right-row weight product is the product over selected labelled
edges. Unselected rows contribute one. -/
theorem edgeSelection_weight_product {K : Type} [CommSemiring K]
    (code : RawCode) (selection : Fin code.right.length → Fin 2)
    (weight : Fin code.right.length → K) :
    (∏ row : Fin code.right.length,
      if selection row = 1 then weight row else 1) =
        ∏ row ∈ selectedRows code selection, weight row := by
  rw [selectedRows, Finset.prod_filter]

/-- The actual matching-palette Holant sum is the ordinary weighted sum
over perfect labelled-edge subsets of its extracted graph. -/
theorem holant_eq_perfectSelections
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hnoloops : NoLoops degrees weights code hcode)
    (hvertices : code.left.length = 2 * m) :
    holant (palette degrees weights) code =
      ∑ selected : {selected : Finset (Fin code.right.length) //
          IsPerfectSelection
            (weightedGraphEdges degrees weights code hcode hnoloops
              hvertices) selected},
        ∏ row ∈ selected.val,
          (weightedGraphEdges degrees weights code hcode hnoloops
            hvertices row).weight := by
  classical
  let edges := weightedGraphEdges degrees weights code hcode hnoloops hvertices
  let weight : Fin code.right.length → K :=
    fun row => weights.getD (code.right.get row).label 0
  let value (selected : Finset (Fin code.right.length)) : K :=
    if IsPerfectSelection edges selected then
      ∏ row ∈ selected, weight row else 0
  rw [holant_palette_eq_weighted_edgeSelections degrees weights code hcode]
  have hpoint (selection : Fin code.right.length → Fin 2) :
      (if LeftOneHot code
          (selectionAssignment degrees weights code hcode selection) then
          ∏ row : Fin code.right.length,
            if selection row = 1 then weight row else 1
        else 0) = value (selectedRows code selection) := by
    rw [edgeSelection_weight_product]
    simp only [value]
    rw [leftOneHot_iff_perfectSelection degrees weights code hcode
      hnoloops hvertices selection]
  change (∑ selection : Fin code.right.length → Fin 2,
      if LeftOneHot code
        (selectionAssignment degrees weights code hcode selection) then
        ∏ row : Fin code.right.length,
          if selection row = 1 then weight row else 1
      else 0) = _
  simp_rw [hpoint]
  have hsum := Equiv.sum_comp (edgeSelectionEquiv code) value
  change (∑ selection : Fin code.right.length → Fin 2,
      value (edgeSelectionEquiv code selection)) = _
  rw [hsum]
  change (∑ selected : Finset (Fin code.right.length),
      if IsPerfectSelection edges selected then
        ∏ row ∈ selected, weight row else 0) = _
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro selected _
  rfl

/-- The semantic matching bridge reaches the normalized unsigned
Pfaffian expansion, with no planarity or sign hypothesis. -/
theorem holant_eq_normalizedMatchingPartition
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hnoloops : NoLoops degrees weights code hcode)
    (hvertices : code.left.length = 2 * m) :
    holant (palette degrees weights) code =
      normalizedMatchingPartition
        (weightedGraphEdges degrees weights code hcode hnoloops hvertices) := by
  rw [holant_eq_perfectSelections degrees weights code hcode
    hnoloops hvertices,
    normalizedMatchingPartition_eq_perfectSelections]

end
end SymPlGH.Problem.Matching
