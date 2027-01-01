module

public import SymPlGH.Problem.NeutralSupportedPairBank
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Open a neutral tensor at an ordered interval

Keep the given interval as the output. Rotating the boundary
places the remaining interval at the input in reverse order.
The entire marked graph, including each interior and boundary
mark, stays in its original palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {retained : Fin a → Bool} {removed : Fin b → Bool}
  (G : ResidueBoundaryGadget R (Fin.append retained removed)) (neutral : G.HasNeutralPorts)

theorem opened_layout {S : Type} (x : Fin a → S) (y : Fin b → S) :
    Fin.append x y ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm =
      operatorContour (y ∘ Fin.rev) x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have index : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.castAdd a j) = Fin.natAdd a j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j a).symm
    simp only [Function.comp_apply,operatorContour,index,Fin.append_right,Fin.append_left,Fin.rev_rev]
  · have index : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.natAdd b j) = Fin.castAdd b j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm
    simp only [Function.comp_apply,operatorContour,index,Fin.append_right,Fin.append_left]

def openedNeutralGadget : ResidueBoundaryGadget R (operatorContour (removed ∘ Fin.rev) retained) :=
  opened_layout retained removed ▸ G.rotateMarkedBoundary

include neutral in
theorem openedNeutralGadget_neutral : G.openedNeutralGadget.HasNeutralPorts := by
  intro i
  unfold openedNeutralGadget
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.rotateMarkedBoundary_current,
    ← opened_layout]
  exact neutral _

/-- Regard a neutral tensor at its actual cut as one native map. -/
def openNeutralTensor :
    MarkedRectangularOperator R (removed ∘ Fin.rev) retained (fun _ => 0) (fun _ => 0) where
  gadget := G.openedNeutralGadget
  entry j := by
    simpa only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,add_zero] using
      G.openedNeutralGadget_neutral neutral (Fin.castAdd a j.rev)
  exit j := by
    simpa only [operatorContour,Fin.append_right,sub_zero] using
      G.openedNeutralGadget_neutral neutral (Fin.natAdd b j)

/-- Reversing the input assignment undoes its boundary reversal
and reads the old tensor, with no change to its values. -/
theorem table_openNeutralTensor (x : Fin a → Fin l ⊕ Fin r) (y : Fin b → Fin l ⊕ Fin r) :
    (G.openNeutralTensor neutral).table x (y ∘ Fin.rev) = G.tensor (Fin.append x y) := by
  change G.openedNeutralGadget.tensor (operatorContour (y ∘ Fin.rev) x) = _
  unfold openedNeutralGadget
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.rotateMarkedBoundary_tensor,
    ← opened_layout]
  congr 1
  funext i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
