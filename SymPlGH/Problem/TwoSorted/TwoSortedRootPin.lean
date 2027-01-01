module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedValue
public import SymPlGH.Problem.Rooted.RootedSelectedFiniteQuery

/-!
# A proper shore orientation is one root-colour restriction

On a connected graph, any nonzero symmetric-block assignment induces
one of the two proper shore orientations. Consequently, fixing the
colour sort at one root selects the complete contribution of the
matching orientation. The theorem uses the actual symmetric block and
the official planar GH rooted value.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open scoped Classical

noncomputable section

/-- The fixed colour set matching one Boolean shore. -/
def coloursOnSide (leftColours rightColours : ℕ) (side : Bool) :
    Finset (Fin (leftColours + rightColours)) :=
  Finset.univ.filter (fun colour => colourSide colour = side)

/-- A nonzero block-matrix term has a proper sort assignment. -/
theorem assignmentSide_proper_of_product_ne_zero
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (assignment : Fin input.val.vertices →
      Fin (leftColours + rightColours))
    (hproduct :
      (∏ edge : Fin input.val.edges.length,
        P.symmetricBlockPresentation.interaction.table
          (assignment ((input.val.toGraph
            (Classical.choose input.property)).src edge))
          (assignment ((input.val.toGraph
            (Classical.choose input.property)).dst edge))) ≠ 0) :
    IsProperSide input (fun vertex => colourSide (assignment vertex)) := by
  intro edge hsame
  apply hproduct
  apply Finset.prod_eq_zero (Finset.mem_univ edge)
  exact symmetricBlock_zero_of_sameSide P.block _ _ hsame

/-- The root sort determines a nonzero term's full orientation on a
connected host. -/
theorem orientationValue_eq_rootSideSum
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (root : Fin input.val.vertices)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side)
    (hconnected : (input.val.toGraph
      (Classical.choose input.property)).Preconnected) :
    orientationValue P input side =
      ∑ colour ∈ coloursOnSide leftColours rightColours (side root),
        rootedValueAt P.symmetricBlockPresentation input root colour := by
  classical
  unfold orientationValue rootedValueAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro assignment _
  let weight : P.field.K :=
    ∏ edge : Fin input.val.edges.length,
      P.symmetricBlockPresentation.interaction.table
        (assignment ((input.val.toGraph
          (Classical.choose input.property)).src edge))
        (assignment ((input.val.toGraph
          (Classical.choose input.property)).dst edge))
  change (if ∀ vertex,
      colourSide (assignment vertex) = side vertex then
        weight else 0) =
    ∑ colour ∈ coloursOnSide leftColours rightColours (side root),
      if assignment root = colour then weight else 0
  have hright :
      (∑ colour ∈ coloursOnSide leftColours rightColours
          (side root),
        if assignment root = colour then weight else 0) =
        if colourSide (assignment root) = side root then
          weight else 0 := by
    rw [Finset.sum_ite_eq]
    simp [coloursOnSide]
  rw [hright]
  by_cases hweight : weight = 0
  · simp [hweight]
  · have hassign : IsProperSide input
        (fun vertex => colourSide (assignment vertex)) :=
      assignmentSide_proper_of_product_ne_zero
        P input assignment hweight
    have hassign' : (input.val.toGraph
        (Classical.choose input.property)).ProperSide
          (fun vertex => colourSide (assignment vertex)) := hassign
    have hproper' : (input.val.toGraph
        (Classical.choose input.property)).ProperSide side := hproper
    have hiff :
        (∀ vertex, colourSide (assignment vertex) = side vertex) ↔
          colourSide (assignment root) = side root := by
      constructor
      · exact fun h => h root
      · intro hroot vertex
        exact hassign'.agreement_of_reachable hproper'
          (hconnected root vertex) hroot
    simp only [hiff]

/-- For a connected two-sorted graph with a left vertex, the declared
block value is the official symmetric-block GH value with vertex zero
restricted to left-block colours. -/
theorem PlaneInput.bareValue_eq_rootLeftRestriction
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput)
    (hleft : 0 < input.val.leftVertices)
    (hconnected : (input.toOrdinaryInput.val.toGraph
      (Classical.choose input.toOrdinaryInput.property)).Preconnected) :
    bareValue P input =
      ∑ colour ∈ coloursOnSide leftColours rightColours false,
        rootedValueAt P.symmetricBlockPresentation
          input.toOrdinaryInput
          ⟨0, by
            change 0 < input.val.leftVertices +
              input.val.rightVertices
            omega⟩ colour := by
  let root : Fin input.toOrdinaryInput.val.vertices :=
    ⟨0, by
      change 0 < input.val.leftVertices +
        input.val.rightVertices
      omega⟩
  have hrootSide : input.val.vertexSide root = false := by
    apply (colourSide_eq_false_iff_lt root).2
    exact hleft
  have hvalue := orientationValue_eq_rootSideSum P
    input.toOrdinaryInput root input.val.vertexSide
    input.declaredSide_proper hconnected
  rw [hrootSide] at hvalue
  exact (orientationValue_declared_eq_bareValue P input).symm.trans
    hvalue

/-- When the declared left shore is empty and a right vertex exists,
vertex zero selects the right colour block instead. -/
theorem PlaneInput.bareValue_eq_rootRightRestriction
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput)
    (hleft : input.val.leftVertices = 0)
    (hright : 0 < input.val.rightVertices)
    (hconnected : (input.toOrdinaryInput.val.toGraph
      (Classical.choose input.toOrdinaryInput.property)).Preconnected) :
    bareValue P input =
      ∑ colour ∈ coloursOnSide leftColours rightColours true,
        rootedValueAt P.symmetricBlockPresentation
          input.toOrdinaryInput
          ⟨0, by
            change 0 < input.val.leftVertices +
              input.val.rightVertices
            omega⟩ colour := by
  let root : Fin input.toOrdinaryInput.val.vertices :=
    ⟨0, by
      change 0 < input.val.leftVertices +
        input.val.rightVertices
      omega⟩
  have hrootSide : input.val.vertexSide root = true := by
    have hnot : input.val.vertexSide root ≠ false := by
      intro hfalse
      have hlt := (colourSide_eq_false_iff_lt root).mp hfalse
      omega
    cases hside : input.val.vertexSide root with
    | false => exact False.elim (hnot hside)
    | true => rfl
  have hvalue := orientationValue_eq_rootSideSum P
    input.toOrdinaryInput root input.val.vertexSide
    input.declaredSide_proper hconnected
  rw [hrootSide] at hvalue
  exact (orientationValue_declared_eq_bareValue P input).symm.trans
    hvalue

end
end SymPlGH.TwoSorted
