module

public import SymPlGH.Problem.Placed.PlacedFieldReaderGram
public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue
public import SymPlGH.Problem.Marked.MarkedCopyKeptCurrents

/-!
# The placed decoder on its two physical control lines

The square and field occupancy maps carry opposite right currents.
Put them in ordered parallel and identify their two outputs.
The merged output is neutral and their two inputs stay exposed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH (copyGatherPins)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Matrix Classical

theorem gather_right_port_current {l r a b : ℕ}
    {P : Presentation l r} {R : ResiduePalette P} {word : Fin (a+(b+1)) → Bool}
    (G : ResidueBoundaryGadget R word)
    (typed : ∀ i : Fin (b+1), word (Fin.natAdd a i) = true) :
    ((G.gatherMarkedCopy true typed).portCurrent (Fin.last a)).2 =
      ∑ i : Fin (b+1), (G.portCurrent (Fin.natAdd a i)).2 := by
  let H := G.gatherMarkedCopy true typed
  have side : shoreSide (H.ports (Fin.last a)) = true := by
    rw [H.typed]
    exact Fin.append_right _ _ 0
  rcases port : H.ports (Fin.last a) with x | y
  · rw [port] at side
    cases side
  · change (R.vertexCurrent H.input (H.ports (Fin.last a))).2 = _
    rw [port]
    change (H.input.graph.val.rightDegree y : ZMod R.rightOrder) -
      ((H.input.rightMarks y).map R.right_grade).sum = _
    rw [G.gatherMarkedCopy_rightCurrent true typed y port]
    apply Finset.sum_congr rfl
    intro i _
    rw [G.copy_gather_input_degree]
    rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (W : MarkedRectangularOperator R rightControl rightControl p p)
  (Y : MarkedRectangularOperator R rightControl rightControl (-p) (-p))

abbrev decoderInput : Fin 2 → Bool := Fin.append rightControl rightControl

theorem tail_right (i : Fin 2) :
    operatorContour decoderInput decoderInput (Fin.natAdd 2 i) = true := by
  rw [operatorContour,Fin.append_right]
  refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

theorem gather_contour :
    copyGatherWord (operatorContour decoderInput decoderInput) true =
      operatorContour decoderInput rightControl := by
  funext i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- This map has the two original control inputs and one merged
neutral output on the same shore. -/
def placedFieldDecoder :
    MarkedRectangularOperator R decoderInput rightControl (Fin.append p (-p)) (fun _ => 0) where
  gadget := gather_contour ▸ (W.parallel Y).gadget.gatherMarkedCopy true tail_right
  entry i := by
    rw [castMarkedWord_current,gatherMarkedCopy_keptCurrent]
    exact (W.parallel Y).entry i
  exit i := by
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    rw [castMarkedWord_current,sub_zero]
    change (((W.parallel Y).gadget.gatherMarkedCopy true tail_right).portCurrent (Fin.last 2)).2 = 0
    rw [gather_right_port_current,Fin.sum_univ_two]
    have first := (W.parallel Y).exit (Fin.castAdd 1 (0 : Fin 1))
    have second := (W.parallel Y).exit (Fin.natAdd 1 (0 : Fin 1))
    change ((W.parallel Y).gadget.portCurrent (Fin.natAdd 2 (0 : Fin 2))).2 - (p 0).2 = 0 at first
    change ((W.parallel Y).gadget.portCurrent (Fin.natAdd 2 (1 : Fin 2))).2 - -(p 0).2 = 0 at second
    rw [sub_eq_zero.mp first,sub_eq_zero.mp second,add_neg_cancel]

/-- The actual neutralized map multiplies the two entries read at
its shared output. Each operand keeps its own charged input. -/
theorem placedFieldDecoder_table (x z y : Fin r) :
    (placedFieldDecoder W Y).table (controlPins y) (Fin.append (controlPins x) (controlPins z)) =
      W.table (controlPins y) (controlPins x) * Y.table (controlPins y) (controlPins z) := by
  change (gather_contour ▸ (W.parallel Y).gadget.gatherMarkedCopy true tail_right :
    ResidueBoundaryGadget R (operatorContour decoderInput rightControl)).tensor
    (operatorContour (Fin.append (controlPins x) (controlPins z)) (controlPins y)) = _
  rw [castMarkedWord_tensor,gatherMarkedCopy_tensor]
  have read : copyGatherPins (b := 1)
      (operatorContour (Fin.append (controlPins (l := l) x) (controlPins z)) (controlPins y)) =
      operatorContour (Fin.append (controlPins x) (controlPins z)) (Fin.append (controlPins y) (controlPins y)) := by
    funext i
    fin_cases i <;> rfl
  rw [read]
  exact W.table_parallel Y (controlPins x) (controlPins z) (controlPins y) (controlPins y)

end SymPlGH.TwoSorted.FieldReaderCycle
