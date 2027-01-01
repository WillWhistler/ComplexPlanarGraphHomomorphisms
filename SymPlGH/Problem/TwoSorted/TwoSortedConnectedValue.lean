module

public import SymPlGH.Problem.TwoSorted.TwoSortedBlockValue
public import SymPlGH.Statement.ConnectedBipartiteSides

/-!
# Connected symmetric-block graphs have two shore orientations

For a nonempty connected bipartite graph, a proper Boolean shore
assignment determines all other proper assignments up to global
complement. The symmetric-block GH value is therefore the sum of its
two oriented contributions.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

/-- The complement of a proper side assignment is proper. -/
theorem IsProperSide.complement
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side) :
    IsProperSide input (fun vertex => !side vertex) := by
  intro edge
  have h := hproper edge
  cases hsrc : side ((input.val.toGraph
      (Classical.choose input.property)).src edge) <;>
    cases hdst : side ((input.val.toGraph
      (Classical.choose input.property)).dst edge) <;>
    simp_all [IsProperSide]

/-- With no bipartition, every symmetric-block assignment has a
same-shore edge and contributes zero. This includes graphs with loops. -/
theorem symmetricBlock_value_zero_of_no_properSide
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (hno : ¬ ∃ side : Fin input.val.vertices → Bool,
      IsProperSide input side) :
    SymPlGH.GHStatement.value P.symmetricBlockPresentation input = 0 := by
  classical
  rw [value_eq_sum_properOrientations]
  apply Finset.sum_eq_zero
  intro side _
  have hbad : ¬ IsProperSide input side := fun h => hno ⟨side, h⟩
  rw [ite_eq_right hbad]
  rfl

/-- On a nonempty connected public graph, the two oriented block
contributions exhaust the ordinary symmetric-block GH value. -/
theorem value_eq_two_orientations_of_connected
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hnonempty : 0 < input.val.vertices)
    (hproper : IsProperSide input side)
    (hconnected : (input.val.toGraph
      (Classical.choose input.property)).Preconnected) :
    SymPlGH.GHStatement.value P.symmetricBlockPresentation input =
      orientationValue P input side +
        orientationValue P input (fun vertex => !side vertex) := by
  classical
  let complement : Fin input.val.vertices → Bool := fun vertex => !side vertex
  haveI : Nonempty (Fin input.val.vertices) := ⟨⟨0, hnonempty⟩⟩
  have hneq : side ≠ complement := by
    intro heq
    have hvalue := congrFun heq ⟨0, hnonempty⟩
    cases hside : side ⟨0, hnonempty⟩ <;>
      simp [complement, hside] at hvalue
  have hcomp : IsProperSide input complement :=
    hproper.complement input side
  have hclassify (other : Fin input.val.vertices → Bool)
      (hother : IsProperSide input other) :
      other = side ∨ other = complement := by
    have hp : (input.val.toGraph
        (Classical.choose input.property)).ProperSide side := hproper
    have ho : (input.val.toGraph
        (Classical.choose input.property)).ProperSide other := hother
    exact hp.eq_or_compl_of_preconnected ho hconnected
  rw [value_eq_sum_properOrientations]
  calc
    (∑ other : Fin input.val.vertices → Bool,
      if IsProperSide input other then orientationValue P input other
      else 0) =
      ∑ other : Fin input.val.vertices → Bool,
        ((if other = side then orientationValue P input other else 0) +
          (if other = complement then orientationValue P input other else 0)) := by
      apply Finset.sum_congr rfl
      intro other _
      by_cases hs : other = side
      · subst other
        simp [hproper, hneq, complement]
      · by_cases hc : other = complement
        · subst other
          simp [hcomp, hs]
        · have hbad : ¬ IsProperSide input other := by
            intro hgood
            rcases hclassify other hgood with heq | heq
            · exact hs heq
            · exact hc heq
          simp [hs, hc, hbad]
    _ = orientationValue P input side +
        orientationValue P input complement := by
      rw [Finset.sum_add_distrib]
      simp

/-- For a connected numbered two-sorted input, the declared two-sorted
value is one of the two terms in its public symmetric-block GH value. -/
theorem PlaneInput.symmetricBlock_value_eq_bareValue_add_reverse
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput)
    (hnonempty : 0 < input.val.leftVertices + input.val.rightVertices)
    (hconnected : (input.toOrdinaryInput.val.toGraph
      (Classical.choose input.toOrdinaryInput.property)).Preconnected) :
    SymPlGH.GHStatement.value P.symmetricBlockPresentation
      input.toOrdinaryInput =
      bareValue P input +
        orientationValue P input.toOrdinaryInput
          (fun vertex => !input.val.vertexSide vertex) := by
  rw [value_eq_two_orientations_of_connected P input.toOrdinaryInput
    input.val.vertexSide hnonempty input.declaredSide_proper hconnected,
    orientationValue_declared_eq_bareValue]

end SymPlGH.TwoSorted
