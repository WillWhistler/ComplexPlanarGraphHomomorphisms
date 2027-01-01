module

public import SymPlGH.Problem.Marked.MarkedCorridorNeutralClosure
public import SymPlGH.Problem.Marked.MarkedCopyKeptCurrents
public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# Exterior trace of a charged right strand

Move the two ends of the trailing strand to one consecutive
boundary interval. Their summed current is zero. Gathering them
keeps the original exposed strand and its current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin 1 → Bool} {currents : Fin 1 → R.PortCurrent}
  {grade : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Colour" => Fin l ⊕ Fin r

theorem MarkedTraceChargedRight.moveTraceEndpoints {S : Type} (out inp : Fin 1 → S) (x : S) :
    operatorContour (Fin.append inp one[x]) (Fin.append out one[x]) ∘
      (finAddFlip : Fin (1+3) ≃ Fin (3+1)).symm =
    Fin.append (m := 2) (n := 2) (operatorContour inp out) (fun _ : Fin 2 => x) := by
  funext i
  fin_cases i <;> rfl
open MarkedTraceChargedRight

variable (G : MarkedRectangularOperator R (Fin.append word (fun _ : Fin 1 => true))
    (Fin.append word (fun _ : Fin 1 => true))
    (Fin.append currents one[grade]) (Fin.append currents one[grade]))

include G in
def movedTrace_markedTraceChargedRight : ResidueBoundaryGadget R (Fin.append (operatorContour word word) (fun _ : Fin 2 => true)) :=
  moveTraceEndpoints word word true ▸ G.gadget.rotateMarkedBoundary (a := 1) (b := 3)

private theorem movedTrace_current (i : Fin 4) :
    G.movedTrace_markedTraceChargedRight.portCurrent i = G.gadget.portCurrent ((finAddFlip : Fin (1+3) ≃ Fin (3+1)).symm i) := by
  unfold movedTrace_markedTraceChargedRight
  rw [castMarkedWord_current,rotateMarkedBoundary_current]

theorem MarkedTraceChargedRight.traceTyped (i : Fin 2) :
    (Fin.append (operatorContour word word) (fun _ : Fin 2 => true)) (Fin.natAdd 2 i) = true :=
  Fin.append_right _ _ i

theorem traceNeutral_markedTraceChargedRight : G.movedTrace_markedTraceChargedRight.CopyGatherNeutral true := by
  apply G.movedTrace_markedTraceChargedRight.copyGatherNeutral_of_portCurrentSum true
  change (∑ j : Fin 2, G.movedTrace_markedTraceChargedRight.portCurrent (Fin.natAdd 2 j)).2 = 0
  rw [Fin.sum_univ_two,Prod.snd_add, G.movedTrace_current,G.movedTrace_current]
  have entrance := G.entry (1 : Fin 2)
  have exit := G.exit (1 : Fin 2)
  change (G.gadget.portCurrent (0 : Fin 4)).2 + grade.2 = 0 at entrance
  change (G.gadget.portCurrent (3 : Fin 4)).2 - grade.2 = 0 at exit
  change (G.gadget.portCurrent (3 : Fin 4)).2 + (G.gadget.portCurrent (0 : Fin 4)).2 = 0
  rw [sub_eq_zero.mp exit, add_comm, entrance]

theorem MarkedTraceChargedRight.tracePrefix :
    (Fin.append (operatorContour word word) (fun _ : Fin 2 => true)) ∘ Fin.castAdd 2 = operatorContour word word :=
  funext (Fin.append_left _ _)

include G in
def traceBody_markedTraceChargedRight : ResidueBoundaryGadget R (operatorContour word word) :=
  tracePrefix ▸ G.movedTrace_markedTraceChargedRight.closeMarkedCopy true (traceTyped (word := word)) G.traceNeutral_markedTraceChargedRight

theorem traceBody_current_markedTraceChargedRight (i : Fin 2) :
    G.traceBody_markedTraceChargedRight.portCurrent i = G.gadget.portCurrent ((finAddFlip : Fin (1+3) ≃ Fin (3+1)).symm (Fin.castAdd 2 i)) := by
  unfold traceBody_markedTraceChargedRight
  rw [castMarkedWord_current,closeMarkedCopy_keptCurrent,G.movedTrace_current]

include G in
/-- Trace the two ends of the same charged trailing right strand.
Its input and output currents cancel at the gathered vertex. -/
def traceChargedRightOfTwo : MarkedRectangularOperator R word word currents currents where
  gadget := G.traceBody_markedTraceChargedRight
  entry i := by
    rw [G.traceBody_current_markedTraceChargedRight]
    fin_cases i
    exact G.entry (0 : Fin 2)
  exit i := by
    rw [G.traceBody_current_markedTraceChargedRight]
    fin_cases i
    exact G.exit (0 : Fin 2)

/-- Tracing the second wire of a two-in two-out charged operator gives the one-in one-out operator
    whose table is the sum over colours `c` of the original table with `c` appended on both sides. -/
theorem table_traceChargedRightOfTwo (y x : Fin 1 → Colour) :
    G.traceChargedRightOfTwo.table y x = ∑ c : Colour,
      G.table (Fin.append y one[c]) (Fin.append x one[c]) := by
  change G.traceBody_markedTraceChargedRight.tensor (operatorContour x y) = _
  unfold traceBody_markedTraceChargedRight
  rw [castMarkedWord_tensor,closeMarkedCopy_tensor]
  apply Finset.sum_congr rfl
  intro c _
  unfold movedTrace_markedTraceChargedRight
  rw [castMarkedWord_tensor,rotateMarkedBoundary_tensor]
  change G.gadget.tensor ((Fin.append (operatorContour x y) (fun _ : Fin 2 => c)) ∘
    (finAddFlip : Fin (1+3) ≃ Fin (3+1))) = _
  rw [← moveTraceEndpoints y x c]
  congr 1
  funext i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.MarkedRectangularOperator
