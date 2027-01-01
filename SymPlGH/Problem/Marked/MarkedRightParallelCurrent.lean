module

public import SymPlGH.Problem.Marked.MarkedBinaryParallel
public import SymPlGH.Problem.Marked.MarkedConjugate
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent

/-!
# Literal current of a parallel right boundary

The joined terminal keeps both original mark words. Its degree
and the mass of its mark word add, so a join with the native
conjugate is neutral.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 2 → Bool}
  (G H : ResidueBoundaryGadget R word)

set_option backward.isDefEq.respectTransparency false in
/-- At a right port, the right current of a parallel join is the sum of the right currents of the
    two gadgets. -/
theorem joinParallel_rightCurrent (i : Fin 2) (right : word i = true) :
    ((G.joinParallel H).portCurrent i).2 = (G.portCurrent i).2 + (H.portCurrent i).2 := by
  let O := G.parallelOccurrence H
  let port := binaryStripPorts (G.ParallelPrivate H) i
  let joined := G.joinParallel H
  have place : joined.ports i = O.vertexNumber port := rfl
  have side : shoreSide (O.vertexNumber port) = true := by
    rw [← place,joined.typed,right]
  have marks :
      Sum.elim (fun _ => []) joined.input.rightMarks (joined.ports i) =
        G.stripRightRows (binaryStripPorts G.StripPrivate i) ++
          H.stripRightRows (binaryStripPorts H.StripPrivate i) := by
    rw [place]
    rcases atPort : O.vertexNumber port with a | b
    · rw [atPort] at side
      cases side
    · change joined.input.rightMarks b = _
      change G.parallelRightRows H (O.vertexNumber.symm (.inr b)) = _
      rw [← atPort, Equiv.symm_apply_apply]
      exact G.parallelRightRows_port H (finTwoEquiv i)
  change ((boundaryVertexDegree joined.input.graph.val (joined.ports i) : ZMod R.rightOrder) -
      ((Sum.elim (fun _ => []) joined.input.rightMarks (joined.ports i)).map R.right_grade).sum) =
    (G.portCurrent i).2 + (H.portCurrent i).2
  rw [G.joinParallel_portDegree H i,marks,List.map_append,List.sum_append,Nat.cast_add,Nat.cast_add]
  simp only [stripRightRows,stripVertex_port,portCurrent,ResiduePalette.vertexCurrent,
    ResiduePalette.currentAt]
  abel

/-- Joining a gadget in parallel with its conjugate gives right current zero at every right port. -/
theorem joinParallel_conjugate_rightCurrent
    (M : MarkedMirrorPlacement R) (i : Fin 2) (right : word i = true) :
    ((G.joinParallel (G.conjugateMarked M)).portCurrent i).2 = 0 := by
  rw [G.joinParallel_rightCurrent _ i right,conjugateMarked_current]
  exact add_neg_cancel _

end SymPlGH.TwoSorted.ResidueBoundaryGadget
