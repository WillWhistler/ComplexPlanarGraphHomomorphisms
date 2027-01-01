module

public import SymPlGH.Problem.Placed.PlacedUnaryField
public import SymPlGH.Problem.Marked.MarkedOperatorState
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum

/-!
# The literal marked state at an original checkerboard site

An isolated point carries the entire original word. Its
compensated current is minus the grade of that word, and its
state is the original marked weight at the fine colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "one[" v "]" => (fun _ : Fin 1 => v)

/-- The component of a physical current supported on the given shore. -/
def shoreComponent (side : Bool) (current : R.PortCurrent) : ZMod (R.shoreOrder side) :=
  match side with
  | false => current.1
  | true => current.2

/-- Two currents in the same shore component differ by a neutral current. -/
theorem neutral_sub_of_shoreComponent (side : Bool) (a b : R.PortCurrent)
    (same : shoreComponent R side a = shoreComponent R side b) :
    R.CurrentNeutral side (a-b) := by
  cases side
  · exact sub_eq_zero.mpr same
  · exact sub_eq_zero.mpr same

variable (side : Bool) (marks : List (ShoreMark P side))

abbrev BlackFaceMarkedPoint.point := (PlacedUnaryField.ofWord R side marks).gadget
open BlackFaceMarkedPoint

theorem point_charge :
    shoreComponent R side ((point R side marks).portCurrent 0) =
      -(EffectiveProduct.markGrade R side marks : ZMod (R.shoreOrder side)) := by
  have grade := congrArg Neg.neg (PlacedUnaryField.ofWord R side marks).compensated
  rw [neg_neg] at grade
  have identify : shoreComponent R side ((point R side marks).portCurrent 0) = (point R side marks).unaryCurrent := by
    cases side
    · exact ((point R false marks).unaryCurrent_left).symm
    · exact ((point R true marks).unaryCurrent_right).symm
  exact identify.trans grade

theorem point_word :
    (fun _ : Fin 1 => side) = operatorContour (Fin.elim0 : Fin 0 → Bool) one[side] := by
  funext i
  have pos : i = Fin.natAdd 0 (0 : Fin 1) := Fin.eq_zero (show Fin 1 from i)
  rw [pos,operatorContour,Fin.append_right]

variable (current : R.PortCurrent)
variable (charge : shoreComponent R side current =
  -(EffectiveProduct.markGrade R side marks : ZMod (R.shoreOrder side)))

include charge in
/-- A physical state from the literal mark word, with the current
needed for the next operator. No other vertex is added. -/
def markedPointState : MarkedRectangularOperator R Fin.elim0 one[side] Fin.elim0 one[current] where
  gadget := point_word side ▸ point R side marks
  entry i := i.elim0
  exit i := by
    have zero : Fin.natAdd 0 i = (0 : Fin 1) := Fin.eq_zero (show Fin 1 from Fin.natAdd 0 i)
    rw [zero,ResidueBoundaryGadget.castMarkedWord_current]
    exact neutral_sub_of_shoreComponent R side _ _ ((point_charge R side marks).trans charge.symm)

private theorem appendEmpty (pins : Fin 1 → Fin l ⊕ Fin r) :
    operatorContour (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) pins = pins := by
  funext i
  have pos : i = Fin.natAdd 0 (0 : Fin 1) := Fin.eq_zero (show Fin 1 from i)
  rw [pos,operatorContour,Fin.append_right]
  rfl

/-- The root entry is exactly the old mark product, with no
extra normalization, and vanishes on the opposite shore. -/
theorem markedPointState_table (pins : Fin 1 → Fin l ⊕ Fin r) :
    (markedPointState R side marks current charge).table pins Fin.elim0 =
      if typed : shoreSide (pins 0) = side then shoreWordValue P side marks ⟨pins 0,typed⟩ else 0 := by
  change (point_word side ▸ point R side marks).tensor (operatorContour Fin.elim0 pins) = _
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,appendEmpty]
  by_cases typed : shoreSide (pins 0) = side
  · rw [dite_eq_left typed]
    have same : pins = one[pins 0] := funext fun i => congrArg pins (Fin.eq_zero i)
    exact (congrArg (point R side marks).tensor same).trans
      (((PlacedUnaryField.ofWord R side marks).read ⟨pins 0,typed⟩).trans (one_mul _))
  · rw [dite_eq_right typed]
    unfold ResidueBoundaryGadget.tensor
    exact ite_eq_right (fun right => typed (right 0))

variable {n : ℕ} {word : Fin n → Bool} {outgoing : Fin n → R.PortCurrent}
variable (body : MarkedRectangularOperator R one[side] word one[current] outgoing)

/-- Sew the complete marked word to the only exposed fine-colour
input. The remaining contour is unchanged. -/
def closeMarkedPoint : MarkedRectangularOperator R Fin.elim0 word Fin.elim0 outgoing :=
  (markedPointState R side marks current charge).series body

/-- The original marked weight is read once as the old input
colour is summed. The actual output is still on the full word. -/
theorem closeMarkedPoint_table (pins : Fin n → Fin l ⊕ Fin r) :
    (closeMarkedPoint R side marks current charge body).table pins Fin.elim0 =
      ∑ x : Colour l r side, body.table pins one[x.val] * shoreWordValue P side marks x := by
  rw [closeMarkedPoint,table_series,Matrix.mul_apply]
  let read (x : Fin l ⊕ Fin r) := if typed : shoreSide x = side then
    body.table pins one[x] * shoreWordValue P side marks ⟨x,typed⟩ else 0
  have sides :
      (∑ word : Fin 1 → Fin l ⊕ Fin r, body.table pins word *
        (markedPointState R side marks current charge).table word Fin.elim0) =
      ∑ x : Fin l ⊕ Fin r, read x := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l ⊕ Fin r))
    intro pin
    have constant : pin = one[pin 0] := funext fun i => congrArg pin (Fin.eq_zero i)
    rw [markedPointState_table]
    change _ = read (pin 0)
    by_cases typed : shoreSide (pin 0) = side
    · simp only [read,dite_eq_left typed]
      exact congrArg (fun z => z * shoreWordValue P side marks ⟨pin 0,typed⟩)
        (congrArg (body.table pins) constant)
    · simp only [read,dite_eq_right typed,mul_zero]
  refine sides.trans ?_
  let correct (x : Fin l ⊕ Fin r) := shoreSide x = side
  let _ : DecidablePred correct := Classical.decPred correct
  calc
    _ = ∑ x, if correct x then read x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases typed : correct x
      · exact (ite_eq_left typed).symm
      · unfold read
        rw [dite_eq_right typed,ite_eq_right typed]
    _ = ∑ x : Colour l r side, read x.val := SymPlGH.Core.finite_predicate_sum correct read
    _ = _ := by
      refine Finset.sum_congr (Finset.ext (fun x => by simp only [Finset.mem_univ])) ?_
      rintro ⟨state,typed⟩ _
      exact dite_eq_left typed

end SymPlGH.TwoSorted.MarkedRectangularOperator
