module

public import SymPlGH.Problem.Marked.MarkedTwoSidedReturn
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# Attach a supported collar to the record exterior

Move the cut to the end of the physical interval, place the
collar at the ordinary prefix, then restore the cut. The middle
wire keeps its current row and its original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem append_swap {C : Type} (u : Fin a → C) (v : Fin b → C) :
    Fin.append u v ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm = Fin.append v u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have index : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.castAdd a j) = Fin.natAdd a j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j a).symm
    simp only [Function.comp_apply,index,Fin.append_left,Fin.append_right]
  · have index : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.natAdd b j) = Fin.castAdd b j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm
    simp only [Function.comp_apply,index,Fin.append_left,Fin.append_right]

namespace ResidueBoundaryGadget

variable {u : Fin a → Bool} {v : Fin b → Bool}
  (G : ResidueBoundaryGadget R (Fin.append u v))

private def rotateAppend : ResidueBoundaryGadget R (Fin.append v u) :=
  append_swap u v ▸ G.rotateMarkedBoundary

end ResidueBoundaryGadget

namespace MarkedTwoSidedReturn

variable {outside : Fin a → Bool} {wire : Fin b → Bool} {current : Fin a → R.PortCurrent}
  (C : MarkedTwoSidedReturn R outside current)
  (G : ResidueBoundaryGadget R (Fin.append outside wire))
  (balanced : ∀ j : Fin a, R.CurrentNeutral (outside j)
    (G.portCurrent (Fin.castAdd b j) + current j))

end MarkedTwoSidedReturn
end SymPlGH.TwoSorted
