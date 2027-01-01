module

public import SymPlGH.Problem.Marked.MarkedCopyClosureValue
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Hide the last neutral output of a marked rectangle

The last output is already a legal private vertex. Forgetting
its boundary address sums its colour and retains every other
position with its original current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {side : Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable (G : MarkedRectangularOperator R u (Fin.append v one[side]) p (Fin.append q one[0]))

private theorem append_last_assoc {X : Type} (x : Fin a → X) (y : Fin b → X) (z : Fin 1 → X) :
    Fin.append (m := a+b) (n := 1) (Fin.append x y) z = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  funext i
  exact congrArg _ (Fin.ext rfl)

theorem lastOutput_word :
    operatorContour u (Fin.append v one[side]) ∘ Fin.castAdd 1 = operatorContour u v := by
  unfold operatorContour
  rw [← append_last_assoc]
  exact funext (Fin.append_left _ _)

private theorem lastOutput_index : (Fin.last (a+b) : Fin (a+(b+1))) = Fin.natAdd a (Fin.natAdd b (0 : Fin 1)) :=
  Fin.ext rfl

private theorem lastOutput_neutral :
    R.CurrentNeutral side (G.gadget.portCurrent (Fin.last (a+b))) := by
  rw [lastOutput_index]
  simpa only [Fin.append_right,sub_zero] using G.exit (Fin.natAdd b (0 : Fin 1))

theorem lastOutput_balanced : G.gadget.LastMarkedPortBalanced := by
  have neutral := G.lastOutput_neutral
  have tag := G.gadget.typed (Fin.last (a+b))
  have lastRead : operatorContour u (Fin.append v one[side]) (Fin.last (a+b)) = side := by
    rw [lastOutput_index,operatorContour,Fin.append_right,Fin.append_right]
  rw [lastRead] at tag
  constructor
  · intro i atPort
    change G.gadget.ports (Fin.last (a+b)) = Sum.inl i at atPort
    have left : side = false := (tag.symm.trans (congrArg shoreSide atPort))
    have legal := (congrArg (fun t => R.CurrentNeutral t (G.gadget.portCurrent (Fin.last (a+b)))) left).mp neutral
    unfold ResidueBoundaryGadget.portCurrent at legal
    rw [atPort] at legal
    change (G.gadget.input.graph.val.leftDegree i : ZMod R.leftOrder) -
      ((G.gadget.input.leftMarks i).map R.left_grade).sum = 0 at legal
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp legal).symm
  · intro i atPort
    change G.gadget.ports (Fin.last (a+b)) = Sum.inr i at atPort
    have right : side = true := (tag.symm.trans (congrArg shoreSide atPort))
    have legal := (congrArg (fun t => R.CurrentNeutral t (G.gadget.portCurrent (Fin.last (a+b)))) right).mp neutral
    unfold ResidueBoundaryGadget.portCurrent at legal
    rw [atPort] at legal
    change (G.gadget.input.graph.val.rightDegree i : ZMod R.rightOrder) -
      ((G.gadget.input.rightMarks i).map R.right_grade).sum = 0 at legal
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp legal).symm

/-- Hide the final output while keeping the rest of the cut. -/
def forgetLastNeutralOutput : MarkedRectangularOperator R u v p q where
  gadget := lastOutput_word ▸ G.gadget.forgetLastMarkedPort G.lastOutput_balanced
  entry i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    change R.CurrentNeutral (u i)
      (G.gadget.portCurrent (Fin.castAdd 1 (Fin.castAdd b i.rev)) + p i)
    rw [Fin.castAdd_castAdd]
    exact G.entry i
  exit i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    change R.CurrentNeutral (v i)
      (G.gadget.portCurrent (Fin.castAdd 1 (Fin.natAdd a i)) - q i)
    have retained : (Fin.castAdd 1 (Fin.natAdd a i) : Fin (a+(b+1))) = Fin.natAdd a (Fin.castAdd 1 i) :=
      Fin.ext rfl
    rw [retained]
    simpa only [Fin.append_left] using G.exit (Fin.castAdd 1 i)

/-- The hidden output contributes the exact sum over its native colour. -/
theorem table_forgetLastNeutralOutput (y : Fin b → Colour) (x : Fin a → Colour) :
    G.forgetLastNeutralOutput.table y x = ∑ c : Colour, G.table (Fin.append y one[c]) x := by
  change (lastOutput_word ▸ G.gadget.forgetLastMarkedPort G.lastOutput_balanced :
    ResidueBoundaryGadget R (operatorContour u v)).tensor (operatorContour x y) = _
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.forgetLastMarkedPort_tensor]
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg G.gadget.tensor (append_last_assoc (x ∘ Fin.rev) y one[c])

end SymPlGH.TwoSorted.MarkedRectangularOperator
