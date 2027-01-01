module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedCopyKeptCurrents
public import SymPlGH.Problem.Marked.MarkedCorridorNeutralClosure
public import SymPlGH.Problem.Marked.MarkedReturnGram

/-!
# A neutral COPY centre for marked maps

Identifying the full input interval enforces one common colour.
The input currents must sum to zero in their common modulus.
The output ports keep their order, degrees, and marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A finite sum of neutral currents is neutral. -/
theorem ResiduePalette.currentNeutral_sum {I : Type} (R : ResiduePalette P) (side : Bool)
    (S : Finset I) (x : I → R.PortCurrent) (h : ∀ i ∈ S, R.CurrentNeutral side (x i)) :
    R.CurrentNeutral side (∑ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => cases side <;> simp [CurrentNeutral]
  | @insert i S fresh ih =>
    rw [Finset.sum_insert fresh]
    exact R.currentNeutral_add side (h i (Finset.mem_insert_self _ _))
      (ih (fun j mem => h j (Finset.mem_insert_of_mem mem)))

namespace MarkedRectangularOperator

variable {u : Fin (b+1) → Bool} {v : Fin a → Bool}
  {p : Fin (b+1) → R.PortCurrent} {q : Fin a → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (side : Bool) (oneShore : ∀ i, u i = side)

theorem input_copy_order {S : Type} (x : Fin (b+1) → S) (y : Fin a → S) :
    operatorContour x y ∘ (finAddFlip : Fin ((b+1)+a) ≃ Fin (a+(b+1))).symm =
      Fin.append y (x ∘ Fin.rev) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have pos : (finAddFlip : Fin ((b+1)+a) ≃ Fin (a+(b+1))).symm (Fin.castAdd (b+1) j) =
      Fin.natAdd (b+1) j := (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j (b+1)).symm
    simp only [Function.comp_apply,pos,operatorContour,Fin.append_right,Fin.append_left]
  · have pos : (finAddFlip : Fin ((b+1)+a) ≃ Fin (a+(b+1))).symm (Fin.natAdd a j) =
      Fin.castAdd a j := (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j a).symm
    simp only [Function.comp_apply,pos,operatorContour,Fin.append_right,Fin.append_left]

def turnForCopy : ResidueBoundaryGadget R (Fin.append v (u ∘ Fin.rev)) :=
  input_copy_order u v ▸ G.gadget.rotateMarkedBoundary

private theorem turnForCopy_current (i : Fin (a+(b+1))) :
    G.turnForCopy.portCurrent i = G.gadget.portCurrent ((finAddFlip : Fin ((b+1)+a) ≃ Fin (a+(b+1))).symm i) := by
  unfold turnForCopy
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.rotateMarkedBoundary_current]

private theorem turnForCopy_input (i : Fin (b+1)) :
    G.turnForCopy.portCurrent (Fin.natAdd a i) = G.gadget.portCurrent (Fin.castAdd a i) := by
  rw [G.turnForCopy_current]
  exact congrArg G.gadget.portCurrent ((Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd i a).symm)

private theorem turnForCopy_output (i : Fin a) :
    G.turnForCopy.portCurrent (Fin.castAdd (b+1) i) = G.gadget.portCurrent (Fin.natAdd (b+1) i) := by
  rw [G.turnForCopy_current]
  exact congrArg G.gadget.portCurrent ((Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i (b+1)).symm)

include oneShore in
theorem copy_tail_tags (i : Fin (b+1)) : Fin.append v (u ∘ Fin.rev) (Fin.natAdd a i) = side := by
  rw [Fin.append_right]
  exact oneShore i.rev

variable (neutral : R.CurrentNeutral side (∑ i, p i))

include oneShore neutral in
theorem copy_tail_law : G.turnForCopy.CopyGatherNeutral side := by
  apply G.turnForCopy.copyGatherNeutral_of_portCurrentSum
  have entry (i : Fin (b+1)) : R.CurrentNeutral side (G.turnForCopy.portCurrent (Fin.natAdd a i) + p i.rev) := by
    rw [G.turnForCopy_input,← oneShore i.rev]
    simpa only [Fin.rev_rev] using G.entry i.rev
  have sumEntry := R.currentNeutral_sum side Finset.univ _ (fun j _ => entry j)
  rw [Finset.sum_add_distrib] at sumEntry
  have reverseSum : (∑ i : Fin (b+1), p i.rev) = ∑ i, p i :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  rw [reverseSum] at sumEntry
  have together := R.currentNeutral_add side sumEntry (R.currentNeutral_neg side neutral)
  rwa [add_neg_cancel_right] at together

theorem copied_input_word : Fin.append v (u ∘ Fin.rev) ∘ Fin.castAdd (b+1) = v :=
  funext (Fin.append_left _ _)

/-- Close the actual input interval at one neutral vertex. -/
def copyInputs : ResidueBoundaryGadget R v :=
  copied_input_word (u := u) (v := v) ▸
    G.turnForCopy.closeMarkedCopy side (copy_tail_tags side oneShore) (G.copy_tail_law side oneShore neutral)

/-- The port current of the copied inputs at `i` is the gadget port current at the corresponding
    input. -/
theorem copyInputs_current (i : Fin a) :
    (G.copyInputs side oneShore neutral).portCurrent i = G.gadget.portCurrent (Fin.natAdd (b+1) i) := by
  unfold copyInputs
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.closeMarkedCopy_keptCurrent,G.turnForCopy_output]

/-- The centre sums once over its physical colour, which appears
at every old input site. -/
theorem copyInputs_tensor (y : Fin a → Fin l ⊕ Fin r) :
    (G.copyInputs side oneShore neutral).tensor y = ∑ x : Fin l ⊕ Fin r, G.table y (fun _ => x) := by
  unfold copyInputs
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.closeMarkedCopy_tensor]
  apply Finset.sum_congr rfl
  intro x _
  change G.turnForCopy.tensor (Fin.append y (fun _ => x)) = G.gadget.tensor (operatorContour (fun _ => x) y)
  unfold turnForCopy
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.rotateMarkedBoundary_tensor]
  congr 1
  change (Fin.append y ((fun _ : Fin (b+1) => x) ∘ Fin.rev)) ∘ finAddFlip = operatorContour (fun _ => x) y
  rw [← input_copy_order (fun _ : Fin (b+1) => x) y]
  funext i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

end MarkedRectangularOperator
end SymPlGH.TwoSorted
