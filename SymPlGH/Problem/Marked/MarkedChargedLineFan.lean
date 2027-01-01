module

public import SymPlGH.Problem.Marked.MarkedChargedLineBundle
public import SymPlGH.Problem.Marked.MarkedInputCopy

/-!
# A charged fan on one ordered shore

The incoming arm has the opposite current at the shared
centre. Its current cancels the sum of the outgoing currents.
The new cut exposes this arm as the single input and keeps
all outputs in their given order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
variable {g : R.PortCurrent} {n : ℕ}

local notation "site[" m "]" => (fun _ : Fin m => side)
local notation "tag[" m "]" => (fun _ : Fin m => g)
local notation "backTag" => (fun _ : Fin 1 => -((n+1) • g))
local notation "inputTag" => (fun _ : Fin 1 => (n+1) • g)
local notation "Colour" => Fin l ⊕ Fin r

theorem fan_uniform (i : Fin (1+(n+1))) : Fin.append site[1] site[n+1] i = side := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

theorem fan_balanced :
    R.CurrentNeutral side (∑ i, Fin.append backTag tag[n+1] i) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_one,Fin.append_left,Fin.append_right]
  have count : (∑ _ : Fin (n+1), g) = (n+1) • g := by simp
  rw [count,neg_add_cancel]
  cases side <;> simp [ResiduePalette.CurrentNeutral]

variable
  (back : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
    (fun _ => -((n+1) • g)) (fun _ => -((n+1) • g)))
  (arm : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
    (fun _ => g) (fun _ => g))

def closedChargedLineFan : ResidueBoundaryGadget R (Fin.append site[1] site[n+1]) :=
  (back.parallel (chargedLineBundle arm n)).copyInputs side fan_uniform fan_balanced

/-- Close only the common centre, with a single input of the
sum charge on the first surviving port. -/
def chargedLineFan : MarkedRectangularOperator R site[1] site[n+1] inputTag tag[n+1] where
  gadget := closedChargedLineFan back arm
  entry j := by
    change R.CurrentNeutral side ((closedChargedLineFan back arm).portCurrent (Fin.castAdd (n+1) j.rev)
      + (n+1) • g)
    rw [closedChargedLineFan, copyInputs_current]
    have h := (back.parallel (chargedLineBundle arm n)).exit (Fin.castAdd (n+1) j.rev)
    simp only [Fin.append_left,sub_neg_eq_add] at h
    exact h
  exit j := by
    change R.CurrentNeutral side ((closedChargedLineFan back arm).portCurrent (Fin.natAdd 1 j) - g)
    rw [closedChargedLineFan, copyInputs_current]
    have h := (back.parallel (chargedLineBundle arm n)).exit (Fin.natAdd 1 j)
    simp only [Fin.append_right] at h
    exact h

/-- Each output sees the same physical colour at the private
centre. The input arm's position agrees with the marked cut. -/
theorem table_chargedLineFan (out : Fin (n+1) → Colour) (input : Fin 1 → Colour) :
    (chargedLineFan back arm).table out input = ∑ x : Colour,
      back.table input (fun _ => x) * ∏ i, arm.table (fun _ => out i) (fun _ => x) := by
  have rotate : input ∘ Fin.rev = input :=
    funext fun i => congrArg input (Subsingleton.elim i.rev i)
  change (closedChargedLineFan back arm).tensor (operatorContour input out) = _
  rw [operatorContour,rotate,closedChargedLineFan,copyInputs_tensor]
  apply Finset.sum_congr rfl
  intro x _
  have packed : (fun _ : Fin (1+(n+1)) => x) = Fin.append (fun _ : Fin 1 => x) (fun _ : Fin (n+1) => x) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  calc
    _ = (back.parallel (chargedLineBundle arm n)).table (Fin.append input out)
        (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin (n+1) => x)) :=
      congrArg ((back.parallel (chargedLineBundle arm n)).table (Fin.append input out)) packed
    _ = _ := by rw [table_parallel,table_chargedLineBundle]

end SymPlGH.TwoSorted.MarkedRectangularOperator
