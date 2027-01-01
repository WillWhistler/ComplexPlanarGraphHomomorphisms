module

public import SymPlGH.Problem.Matching.MatchingLoopGraph
public import SymPlGH.Problem.Matching.MatchingPartitionBridge
public import SymPlGH.Algorithm.Pfaffian.MatchingRelativeOrientation

/-!
# Eliminating loop rows in the matching partition

For positive half-order, zero-weight placeholder edges let the Pfaffian
edge expansion keep the original edge-row index type. Every selection of
a loop contributes zero on both the Holant and graph sides. Every other
selection has the original weights and incidence relation.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical
open scoped symmDiff

noncomputable section

/-- Selected non-loop rows retain their original weights in the graph
with zero-weight loop placeholders. -/
theorem edgeSelection_weight_product_withLoopZeros
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) (hpositive : 0 < m)
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection) :
    (∏ row : Fin code.right.length,
      if selection row = 1 then
        weights.getD (code.right.get row).label 0 else 1) =
      ∏ row ∈ selectedRows code selection,
        (weightedGraphEdgesWithLoopZeros degrees weights code hcode
          hvertices hpositive row).weight := by
  rw [edgeSelection_weight_product]
  apply Finset.prod_congr rfl
  intro row hselected
  exact (weightedGraphEdgesWithLoopZeros_weight_of_nonloop
    degrees weights code hcode hvertices hpositive row
      (havoid row ((mem_selectedRows code selection row).mp hselected))).symm

/-- If a selection contains a loop, its placeholder graph-edge weight
product is zero, whether or not the placeholder set is perfect. -/
theorem edgeSelection_weight_product_zero_of_loop
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) (hpositive : 0 < m)
    (selection : Fin code.right.length → Fin 2)
    (hnot : ¬AvoidsLoops degrees weights code hcode selection) :
    (∏ row ∈ selectedRows code selection,
      (weightedGraphEdgesWithLoopZeros degrees weights code hcode
        hvertices hpositive row).weight) = 0 := by
  have hloop : ∃ row : Fin code.right.length,
      selection row = 1 ∧
        endpointVertex degrees weights code hcode row 0 =
          endpointVertex degrees weights code hcode row 1 := by
    by_contra hnone
    apply hnot
    intro row hselected heq
    exact hnone ⟨row, hselected, heq⟩
  obtain ⟨row, hselected, heq⟩ := hloop
  exact Finset.prod_eq_zero
    ((mem_selectedRows code selection row).mpr hselected)
    (weightedGraphEdgesWithLoopZeros_weight_of_loop
      degrees weights code hcode hvertices hpositive row heq)

/-- Every positive even-order matching-palette Holant code, including
loop codes, equals the weighted perfect-selection partition of its
zero-placeholder graph. -/
theorem holant_eq_perfectSelections_withLoopZeros
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) (hpositive : 0 < m) :
    holant (palette degrees weights) code =
      ∑ selected : {selected : Finset (Fin code.right.length) //
          IsPerfectSelection
            (weightedGraphEdgesWithLoopZeros degrees weights code hcode
              hvertices hpositive) selected},
        ∏ row ∈ selected.val,
          (weightedGraphEdgesWithLoopZeros degrees weights code hcode
            hvertices hpositive row).weight := by
  classical
  let edges := weightedGraphEdgesWithLoopZeros degrees weights code hcode
    hvertices hpositive
  let value (selected : Finset (Fin code.right.length)) : K :=
    if IsPerfectSelection edges selected then
      ∏ row ∈ selected, (edges row).weight else 0
  rw [holant_palette_eq_weighted_edgeSelections degrees weights code hcode]
  have hpoint (selection : Fin code.right.length → Fin 2) :
      (if LeftOneHot code
          (selectionAssignment degrees weights code hcode selection) then
          ∏ row : Fin code.right.length,
            if selection row = 1 then
              weights.getD (code.right.get row).label 0 else 1
        else 0) = value (selectedRows code selection) := by
    by_cases havoid : AvoidsLoops degrees weights code hcode selection
    · rw [edgeSelection_weight_product_withLoopZeros degrees weights code
        hcode hvertices hpositive selection havoid]
      change (if LeftOneHot code
          (selectionAssignment degrees weights code hcode selection) then
          ∏ row ∈ selectedRows code selection, (edges row).weight else 0) =
        if IsPerfectSelection edges (selectedRows code selection) then
          ∏ row ∈ selectedRows code selection, (edges row).weight else 0
      rw [leftOneHot_iff_perfectSelection_withLoopZeros degrees weights
        code hcode hvertices hpositive selection havoid]
    · have hnotOneHot : ¬LeftOneHot code
          (selectionAssignment degrees weights code hcode selection) := by
        intro hleft
        exact havoid (leftOneHot_avoidsLoops degrees weights code hcode
          selection hleft)
      have hzero := edgeSelection_weight_product_zero_of_loop
        degrees weights code hcode hvertices hpositive selection havoid
      simp [value, hnotOneHot, edges, hzero]
  simp_rw [hpoint]
  have hsum := Equiv.sum_comp (edgeSelectionEquiv code) value
  change (∑ selection : Fin code.right.length → Fin 2,
      value (edgeSelectionEquiv code selection)) = _
  rw [hsum]
  change (∑ selected : Finset (Fin code.right.length),
      if IsPerfectSelection edges selected then
        ∏ row ∈ selected, (edges row).weight else 0) = _
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro selected _
  rfl

/-- Normalized unsigned Pfaffian matching expansion for every positive
even-order matching-palette Holant code, including loop codes. -/
theorem holant_eq_normalizedMatchingPartition_withLoopZeros
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) (hpositive : 0 < m) :
    holant (palette degrees weights) code =
      normalizedMatchingPartition
        (weightedGraphEdgesWithLoopZeros degrees weights code hcode
          hvertices hpositive) := by
  rw [holant_eq_perfectSelections_withLoopZeros degrees weights code hcode
    hvertices hpositive,
    normalizedMatchingPartition_eq_perfectSelections]

/-- A well-formed matching-palette code with no left vertices has no
right edge rows and is therefore loopless. -/
theorem noLoops_of_zero_halfOrder
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) (hzero : m = 0) :
    NoLoops degrees weights code hcode := by
  intro row
  have hlength : code.left.length = 0 := by omega
  let vertex : Fin 0 := finCongr hlength
    (endpointVertex degrees weights code hcode row 0)
  exact vertex.elim0

/-- Pfaffian edges for any even-order matching-palette code. The zero-order
case has no edge rows; all positive-order loop rows are replaced by
zero-weight non-loop edges. -/
def allMatchingGraphEdges
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) :
    Fin code.right.length → Edge K (2 * m) :=
  if hzero : m = 0 then
    weightedGraphEdges degrees weights code hcode
      (noLoops_of_zero_halfOrder degrees weights code hcode
        hvertices hzero) hvertices
  else
    weightedGraphEdgesWithLoopZeros degrees weights code hcode
      hvertices (by omega)

/-- The actual matching-palette Holant value equals the normalized
unsigned Pfaffian expansion on every even-order well-formed code. Loop
rows, parallel edges, and zero weights are all allowed. -/
theorem holant_eq_normalizedMatchingPartition_allEven
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m) :
    holant (palette degrees weights) code =
      normalizedMatchingPartition
        (allMatchingGraphEdges degrees weights code hcode hvertices) := by
  by_cases hzero : m = 0
  · rw [allMatchingGraphEdges, dite_eq_left hzero]
    exact holant_eq_normalizedMatchingPartition degrees weights code hcode
      (noLoops_of_zero_halfOrder degrees weights code hcode hvertices hzero)
      hvertices
  · rw [allMatchingGraphEdges, dite_eq_right hzero]
    exact holant_eq_normalizedMatchingPartition_withLoopZeros
      degrees weights code hcode hvertices (by omega)

end
end SymPlGH.Problem.Matching
