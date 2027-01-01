module

public import SymPlGH.Problem.Marked.MarkedUnaryRootWord
public import SymPlGH.Problem.Marked.MarkedUnaryPhaseNormalization
public import SymPlGH.Problem.Marked.MarkedCopyGatheringGrade

/-!
# Compensated current under unary identification

The joined root gains the degrees and the literal words of
both constituent roots. Its current on its shore is additive.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The merged terminal carries the sum of its incident left-shore currents. -/
theorem gatheredCurrent_left {a b : ℕ} {word : Fin (a+(b+1)) → Bool}
    (G : ResidueBoundaryGadget R word) (typed : ∀ j, word (Fin.natAdd a j) = false) :
    ((G.gatherMarkedCopy false typed).portCurrent (Fin.last a)).1 =
      ∑ j : Fin (b+1), (G.portCurrent (Fin.natAdd a j)).1 := by
  let H := G.gatherMarkedCopy false typed
  have shore : shoreSide (H.ports (Fin.last a)) = false := by
    rw [H.typed]
    exact Fin.append_right _ _ (0 : Fin 1)
  rcases root : H.ports (Fin.last a) with i | i
  · change (R.vertexCurrent H.input (H.ports (Fin.last a))).1 = _
    rw [root]
    change (H.input.graph.val.leftDegree i : ZMod R.leftOrder) - ((H.input.leftMarks i).map R.left_grade).sum = _
    rw [G.gatherMarkedCopy_leftCurrent false typed i root]
    apply Finset.sum_congr rfl
    intro j _
    rw [G.copy_gather_input_degree]
    rfl
  · rw [root] at shore
    cases shore

/-- The merged terminal carries the sum of its incident right-shore currents. -/
theorem gatheredCurrent_right {a b : ℕ} {word : Fin (a+(b+1)) → Bool}
    (G : ResidueBoundaryGadget R word) (typed : ∀ j, word (Fin.natAdd a j) = true) :
    ((G.gatherMarkedCopy true typed).portCurrent (Fin.last a)).2 =
      ∑ j : Fin (b+1), (G.portCurrent (Fin.natAdd a j)).2 := by
  let H := G.gatherMarkedCopy true typed
  have shore : shoreSide (H.ports (Fin.last a)) = true := by
    rw [H.typed]
    exact Fin.append_right _ _ (0 : Fin 1)
  rcases root : H.ports (Fin.last a) with i | i
  · rw [root] at shore
    cases shore
  · change (R.vertexCurrent H.input (H.ports (Fin.last a))).2 = _
    rw [root]
    change (H.input.graph.val.rightDegree i : ZMod R.rightOrder) - ((H.input.rightMarks i).map R.right_grade).sum = _
    rw [G.gatherMarkedCopy_rightCurrent true typed i root]
    apply Finset.sum_congr rfl
    intro j _
    rw [G.copy_gather_input_degree]
    rfl

/-- Identification adds the original two compensated root currents. -/
theorem joinUnaryMarked_current {side : Bool}
    (G H : ResidueBoundaryGadget R (fun _ : Fin 1 => side)) :
    (G.joinUnaryMarked H).unaryCurrent = G.unaryCurrent + H.unaryCurrent := by
  cases side
  · rw [unaryCurrent_left,unaryCurrent_left,unaryCurrent_left,joinUnaryMarked,castMarkedWord_current]
    rw [show (0 : Fin (0+1)) = Fin.last 0 from rfl,gatheredCurrent_left]
    rw [Fin.sum_univ_two,disjointMarked_portCurrent]
    rfl
  · rw [unaryCurrent_right,unaryCurrent_right,unaryCurrent_right,joinUnaryMarked,castMarkedWord_current]
    rw [show (0 : Fin (0+1)) = Fin.last 0 from rfl,gatheredCurrent_right]
    rw [Fin.sum_univ_two,disjointMarked_portCurrent]
    rfl

end SymPlGH.TwoSorted.ResidueBoundaryGadget
