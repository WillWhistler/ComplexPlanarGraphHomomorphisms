module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourChoiceSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColouringHardSource

/-!
# Proper three-colourings in the checked graph-matrix source

The fixed rational unequal-colour matrix is the indicator of a
proper colouring on every ordered edge occurrence. Its partition
function is the cardinality of proper assignments, including graphs
with loops, repeated edges, and isolated declared vertices.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The product of the three-colouring matrix over the edges is the indicator of a proper
    colouring. -/
theorem threeColouringMatrix_edgeProduct_indicator
    {n : ℕ} (edges : List (Fin n × Fin n))
    (colour : Fin n → Fin 3) :
    (∏ index : Fin edges.length,
      threeColouringMatrix
        (colour (edges[index].1)) (colour (edges[index].2))) =
      if ProperThreeColouring edges colour then (1 : ℚ) else 0 := by
  classical
  by_cases hproper : ProperThreeColouring edges colour
  · rw [ite_eq_left hproper]
    apply Finset.prod_eq_one
    intro index _
    have hne := hproper (edges[index])
      (List.getElem_mem index.isLt)
    simp only [threeColouringMatrix]
    rw [ite_eq_right hne]
  · rw [ite_eq_right hproper]
    unfold ProperThreeColouring at hproper
    push Not at hproper
    obtain ⟨edge, hedge, heq⟩ := hproper
    obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hedge
    apply Finset.prod_eq_zero (Finset.mem_univ index)
    have heq' : colour (edges[index].1) =
        colour (edges[index].2) := by
      change edges[index] = edge at hindex
      rw [hindex]
      exact heq
    simp only [threeColouringMatrix]
    rw [ite_eq_left heq']

/-- The public rational matrix value equals the natural number of
proper three-colourings, cast into the fixed rational field. -/
theorem threeColouringGraphValue_eq_properCard
    (source : Code) :
    value threeColouringMatrix source =
      (Nat.card
        {colour : Fin source.val.variableCount → Fin 3 //
          ProperThreeColouring (edgesOfCode source) colour} : ℚ) := by
  classical
  conv_lhs => rw [← ofEdges_edgesOfCode source,
    value_ofEdges]
  simp_rw [threeColouringMatrix_edgeProduct_indicator]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  simp

end SymPlGH.Problem.GraphMatrix
