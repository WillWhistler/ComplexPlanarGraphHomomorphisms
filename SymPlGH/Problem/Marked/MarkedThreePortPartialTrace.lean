module

public import SymPlGH.Problem.Marked.MarkedCorridorNeutralClosure
public import SymPlGH.Problem.Marked.MarkedCopyKeptCurrents
public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# Exterior trace beside a charged two-port cut

Move the two ends of the trailing strand to one consecutive
boundary interval. Their summed current is zero. Gathering them
keeps the original four exposed currents, including those of a
carrier and its dual.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin 2 → Bool} {currents : Fin 2 → R.PortCurrent} {side : Bool}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Colour" => Fin l ⊕ Fin r

theorem MarkedThreePortPartialTrace.moveTraceEndpoints {S : Type} (out inp : Fin 2 → S) (x : S) :
    operatorContour (Fin.append inp one[x]) (Fin.append out one[x]) ∘
      (finAddFlip : Fin (1+5) ≃ Fin (5+1)).symm =
    Fin.append (m := 4) (n := 2) (operatorContour inp out) (fun _ : Fin 2 => x) := by
  funext i
  fin_cases i <;> rfl
open MarkedThreePortPartialTrace

variable (G : MarkedRectangularOperator R (Fin.append word (fun _ : Fin 1 => side))
    (Fin.append word (fun _ : Fin 1 => side))
    (Fin.append currents (fun _ : Fin 1 => 0)) (Fin.append currents (fun _ : Fin 1 => 0)))

include G in
def movedTrace_markedThreePortPartialTrace : ResidueBoundaryGadget R (Fin.append (operatorContour word word) (fun _ : Fin 2 => side)) :=
  moveTraceEndpoints word word side ▸ G.gadget.rotateMarkedBoundary (a := 1) (b := 5)

private theorem movedTrace_current (i : Fin 6) :
    G.movedTrace_markedThreePortPartialTrace.portCurrent i = G.gadget.portCurrent ((finAddFlip : Fin (1+5) ≃ Fin (5+1)).symm i) := by
  unfold movedTrace_markedThreePortPartialTrace
  rw [castMarkedWord_current,rotateMarkedBoundary_current]

theorem MarkedThreePortPartialTrace.traceTyped (i : Fin 2) :
    (Fin.append (operatorContour word word) (fun _ : Fin 2 => side)) (Fin.natAdd 4 i) = side :=
  Fin.append_right _ _ i

theorem traceNeutral_markedThreePortPartialTrace : G.movedTrace_markedThreePortPartialTrace.CopyGatherNeutral side := by
  apply G.movedTrace_markedThreePortPartialTrace.copyGatherNeutral_of_portCurrentSum side
  rw [Fin.sum_univ_two,G.movedTrace_current,G.movedTrace_current]
  have entrance := G.entry (2 : Fin 3)
  have exit := G.exit (2 : Fin 3)
  change R.CurrentNeutral side (G.gadget.portCurrent (0 : Fin 6) + 0) at entrance
  change R.CurrentNeutral side (G.gadget.portCurrent (5 : Fin 6) - 0) at exit
  change R.CurrentNeutral side (G.gadget.portCurrent (5 : Fin 6) + G.gadget.portCurrent (0 : Fin 6))
  exact R.currentNeutral_add side (by simpa only [sub_zero] using exit) (by simpa only [add_zero] using entrance)

theorem MarkedThreePortPartialTrace.tracePrefix :
    (Fin.append (operatorContour word word) (fun _ : Fin 2 => side)) ∘ Fin.castAdd 2 = operatorContour word word :=
  funext (Fin.append_left _ _)

include G in
def traceBody_markedThreePortPartialTrace : ResidueBoundaryGadget R (operatorContour word word) :=
  tracePrefix ▸ G.movedTrace_markedThreePortPartialTrace.closeMarkedCopy side (traceTyped (word := word)) G.traceNeutral_markedThreePortPartialTrace

theorem traceBody_current_markedThreePortPartialTrace (i : Fin 4) :
    G.traceBody_markedThreePortPartialTrace.portCurrent i = G.gadget.portCurrent ((finAddFlip : Fin (1+5) ≃ Fin (5+1)).symm (Fin.castAdd 2 i)) := by
  unfold traceBody_markedThreePortPartialTrace
  rw [castMarkedWord_current,closeMarkedCopy_keptCurrent,G.movedTrace_current]

include G in
/-- Trace only the two ends of the neutral trailing strand. The
unchanged first two currents may carry any prescribed charges. -/
def traceLastOfThree : MarkedRectangularOperator R word word currents currents where
  gadget := G.traceBody_markedThreePortPartialTrace
  entry i := by
    rw [G.traceBody_current_markedThreePortPartialTrace]
    fin_cases i
    · exact G.entry (0 : Fin 3)
    · exact G.entry (1 : Fin 3)
  exit i := by
    rw [G.traceBody_current_markedThreePortPartialTrace]
    fin_cases i
    · exact G.exit (0 : Fin 3)
    · exact G.exit (1 : Fin 3)

/-- Tracing the last port of a three-port operator sums the table over that colour. -/
theorem table_traceLastOfThree (y x : Fin 2 → Colour) :
    G.traceLastOfThree.table y x = ∑ c : Colour,
      G.table (Fin.append y one[c]) (Fin.append x one[c]) := by
  change G.traceBody_markedThreePortPartialTrace.tensor (operatorContour x y) = _
  unfold traceBody_markedThreePortPartialTrace
  rw [castMarkedWord_tensor,closeMarkedCopy_tensor]
  apply Finset.sum_congr rfl
  intro c _
  unfold movedTrace_markedThreePortPartialTrace
  rw [castMarkedWord_tensor,rotateMarkedBoundary_tensor]
  change G.gadget.tensor ((Fin.append (operatorContour x y) (fun _ : Fin 2 => c)) ∘
    (finAddFlip : Fin (1+5) ≃ Fin (5+1))) = _
  rw [← moveTraceEndpoints y x c]
  congr 1
  funext i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.MarkedRectangularOperator
