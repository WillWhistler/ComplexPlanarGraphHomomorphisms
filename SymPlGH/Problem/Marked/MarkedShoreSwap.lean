module

public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwapTensor
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# Exchange both shores of an ordered charged cut

The original occurrence order and the two ordered words are
preserved. Each literal current is carried by the exchanged
shore and each exact table entry keeps its palette coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The mirror labels and degree periods belong to the same
physical shores after the exchange. -/
def MarkedMirrorPlacement.swapShores (M : MarkedMirrorPlacement R) : MarkedMirrorPlacement R.transpose where
  period := M.period
  positive := M.positive
  leftDivides := M.rightDivides
  rightDivides := M.leftDivides
  leftLabel := M.rightLabel
  rightLabel := M.leftLabel
  left_grade := M.right_grade
  right_grade := M.left_grade

private theorem boundaryDegree_swapShores (G : PlaneInput) (x : ShoreVertices G.val) :
    boundaryVertexDegree G.swapShores.val x.swap = boundaryVertexDegree G.val x := by
  have degree := G.swapShoresIncidence.degree_eq x
  rw [MultiGraph.degree_reverse] at degree
  rcases x with i | i
  · change G.swapShores.val.rightDegree i = G.val.leftDegree i
    exact (GraphCode.rightDegree_eq_multigraphDegree _ (Classical.choose G.swapShores.property) i).trans
      (degree.trans (GraphCode.leftDegree_eq_multigraphDegree _ (Classical.choose G.property) i).symm)
  · change G.swapShores.val.leftDegree i = G.val.rightDegree i
    exact (GraphCode.leftDegree_eq_multigraphDegree _ (Classical.choose G.swapShores.property) i).trans
      (degree.trans (GraphCode.rightDegree_eq_multigraphDegree _ (Classical.choose G.property) i).symm)

namespace ResidueBoundaryGadget

variable {n : ℕ} {u v : Fin n → Bool} (G : ResidueBoundaryGadget R u)

/-- The two components of a port current are exchanged along
with its two shore types. The physical port stays in position. -/
theorem swapShores_portCurrent (flip : ∀ i, v i = !u i) (i : Fin n) :
    (G.swapShores flip).portCurrent i = (G.portCurrent i).swap := by
  change R.transpose.vertexCurrent G.input.swapShores (G.ports i).swap =
    (R.vertexCurrent G.input (G.ports i)).swap
  unfold ResiduePalette.vertexCurrent
  change R.transpose.currentAt (boundaryVertexDegree G.input.graph.swapShores.val (G.ports i).swap) _ _ = _
  rw [boundaryDegree_swapShores]
  generalize G.ports i = x
  cases x <;> rfl

end ResidueBoundaryGadget

namespace MarkedRectangularOperator

variable {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q)

theorem swapped_contour (u : Fin a → Bool) (v : Fin b → Bool) (i : Fin (a+b)) :
    operatorContour (Bool.not ∘ u) (Bool.not ∘ v) i = !operatorContour u v i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply]

theorem swapped_current_neutral (side : Bool) (x : R.PortCurrent) :
    R.transpose.CurrentNeutral (!side) x.swap ↔ R.CurrentNeutral side x := by
  cases side <;> rfl

/-- Swap both physical shores without changing either cut order. -/
def swapShores : MarkedRectangularOperator R.transpose (Bool.not ∘ u) (Bool.not ∘ v)
    (Prod.swap ∘ p) (Prod.swap ∘ q) where
  gadget := G.gadget.swapShores (swapped_contour u v)
  entry j := by
    rw [ResidueBoundaryGadget.swapShores_portCurrent]
    change R.transpose.CurrentNeutral (!(u j)) ((G.gadget.portCurrent (Fin.castAdd b j.rev) + p j).swap)
    exact (swapped_current_neutral (u j) _).2 (G.entry j)
  exit j := by
    rw [ResidueBoundaryGadget.swapShores_portCurrent]
    change R.transpose.CurrentNeutral (!(v j)) ((G.gadget.portCurrent (Fin.natAdd a j) - q j).swap)
    exact (swapped_current_neutral (v j) _).2 (G.exit j)

/-- The exact physical coefficient read follows the same ordered
port positions under the exchange of their shore colour names. -/
theorem table_swapShores (out : Fin b → Fin l ⊕ Fin r) (input : Fin a → Fin l ⊕ Fin r) :
    G.swapShores.table (Sum.swap ∘ out) (Sum.swap ∘ input) = G.table out input := by
  change (G.gadget.swapShores (swapped_contour u v)).tensor (operatorContour (Sum.swap ∘ input) (Sum.swap ∘ out)) =
    G.gadget.tensor (operatorContour input out)
  have pins : operatorContour (Sum.swap ∘ input) (Sum.swap ∘ out) = Sum.swap ∘ operatorContour input out := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply]
  rw [pins,ResidueBoundaryGadget.swapShores_tensor]

end MarkedRectangularOperator
end SymPlGH.TwoSorted
