module

public import SymPlGH.Diagram.OrderedGadgetMiddleFoldSum
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Explicit boundary coordinates for asymmetric middle closure

The recursively restored interface assignment is the four ordered blocks
`left outer, reversed left interface, right interface, right outer`.
The outer blocks may have unequal widths.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH.Encoding.FinRemoval
open SymPlGH.Encoding.IndexRemoval
open SymPlGH.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Explicit coordinates for a partially glued middle interface. -/
def flatMiddleAssignment (left_width right_width remaining : ℕ)
    (outer : Fin (left_width + right_width) → Domain domainCardinality)
    (middle : Fin remaining → Domain domainCardinality)
    (index : Fin (left_width + remaining + remaining + right_width)) :
    Domain domainCardinality :=
  if hfirst : index.val < left_width then
    outer ⟨index.val, by omega⟩
  else if hleft : index.val < left_width + remaining then
    middle ⟨left_width + remaining - 1 - index.val, by omega⟩
  else if hright : index.val < left_width + remaining + remaining then
    middle ⟨index.val - (left_width + remaining), by omega⟩
  else
    outer ⟨index.val - (remaining + remaining), by omega⟩

/-- The canonical two-index deletion shifts surviving positions past the
adjacent middle pair by exactly two. -/
theorem middleSurvivor_value
    (left_width right_width remaining : ℕ)
    (index : Fin (left_width + (remaining + 1) +
      (remaining + 1) + right_width))
    (hleft : index ≠ middleLeftIndex left_width right_width remaining)
    (hright : index ≠ middleRightIndex left_width right_width remaining) :
    (removeTwoEquivOfDistinct
      (middleLeftIndex left_width right_width remaining)
      (middleRightIndex left_width right_width remaining)
      (middleLeftIndex_ne_rightIndex left_width right_width remaining)
      ⟨index, hleft, hright⟩).val =
        if index.val < left_width + remaining then
          index.val else index.val - 2 := by
  rw [removeTwoEquivOfDistinct_val]
  have hp : index.val ≠ left_width + remaining := by
    intro heq
    apply hleft
    apply Fin.ext
    exact heq
  have hq : index.val ≠ left_width + remaining + 1 := by
    intro heq
    apply hright
    apply Fin.ext
    exact heq
  change compressTwo (left_width + remaining)
    (left_width + remaining + 1) index.val = _
  unfold compressTwo removedBelow
  split_ifs <;> omega

/-- Deleting one middle pair turns the explicit four-block assignment into
the assignment for one fewer pair, with the first middle value removed. -/
private theorem flatMiddleAssignment_step
    (left_width right_width remaining : ℕ)
    (outer : Fin (left_width + right_width) → Domain domainCardinality)
    (middle : Fin (remaining + 1) → Domain domainCardinality) :
    flatMiddleAssignment left_width right_width (remaining + 1) outer middle =
      extendBoundaryAssignment
        (middleLeftIndex left_width right_width remaining)
        (middleRightIndex left_width right_width remaining)
        ((flatMiddleAssignment left_width right_width remaining outer
          (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
          removeTwoEquivOfDistinct
            (middleLeftIndex left_width right_width remaining)
            (middleRightIndex left_width right_width remaining)
            (middleLeftIndex_ne_rightIndex left_width right_width remaining))
        (middle 0) := by
  funext index
  let left := middleLeftIndex left_width right_width remaining
  let right := middleRightIndex left_width right_width remaining
  by_cases hleft : index = left
  · subst index
    simp [left, flatMiddleAssignment,
      middleLeftIndex, middleRightIndex]
  by_cases hright : index = right
  · subst index
    have hnotFirst :
        ¬ left_width + remaining + 1 < left_width := by omega
    have hnotLeft :
        ¬ left_width + remaining + 1 <
          left_width + (remaining + 1) := by omega
    have hrightBlock :
        left_width + remaining + 1 <
          left_width + (remaining + 1) + (remaining + 1) := by omega
    simp [right, flatMiddleAssignment,
      middleLeftIndex, middleRightIndex,
      hnotFirst, hnotLeft, hrightBlock]
  let survivor : {candidate : Fin (left_width + (remaining + 1) +
      (remaining + 1) + right_width) //
      candidate ≠ left ∧ candidate ≠ right} :=
    ⟨index, hleft, hright⟩
  change flatMiddleAssignment left_width right_width (remaining + 1) outer middle index =
    extendBoundaryAssignment left right
      ((flatMiddleAssignment left_width right_width remaining outer
        (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
        removeTwoEquivOfDistinct left right
          (middleLeftIndex_ne_rightIndex left_width right_width remaining))
      (middle 0) survivor.val
  rw [extendBoundaryAssignment_surviving]
  let smaller := Fin.cast (by omega :
      (left_width + (remaining + 1) + (remaining + 1) + right_width) - 2 =
        left_width + remaining + remaining + right_width)
      (removeTwoEquivOfDistinct left right
        (middleLeftIndex_ne_rightIndex left_width right_width remaining) survivor)
  change flatMiddleAssignment left_width right_width (remaining + 1) outer middle index =
    flatMiddleAssignment left_width right_width remaining outer
      (middle ∘ Fin.succ) smaller
  have hvalue : smaller.val =
      if index.val < left_width + remaining then
        index.val else index.val - 2 := by
    simpa only [smaller, Fin.val_cast] using
      middleSurvivor_value left_width right_width remaining index hleft hright
  have hp : index.val ≠ left_width + remaining := by
    intro heq
    apply hleft
    apply Fin.ext
    exact heq
  have hq : index.val ≠ left_width + remaining + 1 := by
    intro heq
    apply hright
    apply Fin.ext
    exact heq
  by_cases hfirst : index.val < left_width
  · have hsmall : smaller.val = index.val := by
      rw [hvalue, ite_eq_left (by omega)]
    simp [flatMiddleAssignment, hfirst, hsmall]
  by_cases hinterface : index.val < left_width + remaining
  · have hsmall : smaller.val = index.val := by
      rw [hvalue, ite_eq_left hinterface]
    have hbigFirst : ¬ index.val < left_width := by omega
    have hsuccLeft : index.val < left_width + (remaining + 1) := by omega
    simp [flatMiddleAssignment, hbigFirst,
      hinterface, hsuccLeft, hsmall]
    apply congrArg middle
    apply Fin.ext
    change left_width + remaining - index.val =
      left_width + remaining - 1 - index.val + 1
    omega
  by_cases hrightBlock : index.val <
      left_width + (remaining + 1) + (remaining + 1)
  · have hsmall : smaller.val = index.val - 2 := by
      rw [hvalue, ite_eq_right hinterface]
    have hsmallFirst : ¬ smaller.val < left_width := by omega
    have hsmallLeft : ¬ smaller.val < left_width + remaining := by omega
    have hsmallRight : smaller.val < left_width + remaining + remaining := by omega
    have hbigFirst : ¬ index.val < left_width := by omega
    have hbigLeft : ¬ index.val < left_width + (remaining + 1) := by omega
    simp [flatMiddleAssignment, hbigFirst, hbigLeft,
      hsmallFirst, hsmallLeft, hsmallRight, hrightBlock]
    apply congrArg middle
    apply Fin.ext
    change index.val - (left_width + (remaining + 1)) =
      smaller.val - (left_width + remaining) + 1
    rw [hsmall]
    omega
  · have hsmall : smaller.val = index.val - 2 := by
      rw [hvalue, ite_eq_right hinterface]
    have hsmallFirst : ¬ smaller.val < left_width := by omega
    have hsmallLeft : ¬ smaller.val < left_width + remaining := by omega
    have hsmallRight : ¬ smaller.val < left_width + remaining + remaining := by omega
    have hbigFirst : ¬ index.val < left_width := by omega
    have hbigLeft : ¬ index.val < left_width + (remaining + 1) := by omega
    simp [flatMiddleAssignment, hbigFirst, hbigLeft,
      hsmallFirst, hsmallLeft, hsmallRight, hrightBlock]
    apply congrArg outer
    apply Fin.ext
    change index.val - ((remaining + 1) + (remaining + 1)) =
      smaller.val - (remaining + remaining)
    rw [hsmall]
    omega

/-- The restored assignment of the vertical fold has exactly the expected
four ordered boundary blocks. -/
theorem expandMiddleAssignment_eq_flat
    (left_width right_width remaining : ℕ)
    (gadget : OrderedGadget R domainCardinality
      (left_width + remaining + remaining + right_width))
    (outer : Fin (left_width + right_width) → Domain domainCardinality)
    (middle : Fin remaining → Domain domainCardinality) :
    expandMiddleAssignment left_width right_width remaining gadget outer middle =
      flatMiddleAssignment left_width right_width remaining outer middle := by
  induction remaining with
  | zero =>
      funext index
      by_cases hfirst : index.val < left_width
      · simp [expandMiddleAssignment, flatMiddleAssignment, hfirst]
      · simp [expandMiddleAssignment, flatMiddleAssignment, hfirst]
  | succ remaining induction =>
      change
        extendBoundaryAssignment
          (middleLeftIndex left_width right_width remaining)
          (middleRightIndex left_width right_width remaining)
          ((expandMiddleAssignment left_width right_width remaining
            (middleStep left_width right_width remaining gadget)
            outer (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
            removeTwoEquivOfDistinct
              (middleLeftIndex left_width right_width remaining)
              (middleRightIndex left_width right_width remaining)
              (middleLeftIndex_ne_rightIndex left_width right_width remaining))
          (middle 0) = _
      rw [induction (middleStep left_width right_width remaining gadget)
        (middle ∘ Fin.succ)]
      exact (flatMiddleAssignment_step left_width right_width remaining outer middle).symm

end SymPlGH.Diagram.OrderedGadget
