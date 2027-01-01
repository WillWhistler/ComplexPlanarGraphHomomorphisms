module

public import SymPlGH.Problem.Marked.MarkedSourceBundle
public import SymPlGH.Problem.Marked.MarkedOrderedReindex

/-!
# The original negative edge as a cap on its two old arms

The square is the original two-edge paid graph. Its clockwise
boundary has the right and then the left pin. Reading both as
inputs gives their left-then-right word and the two negative
original requested currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "left" => (fun _ : Fin 1 => false)
local notation "right" => (fun _ : Fin 1 => true)
local notation "ports" => Fin.append (left) (right)
local notation "negative" => (fun _ : Fin 1 => -((2 : ℕ) : R.PortCurrent))
local notation "currents" => Fin.append (negative) (negative)
local notation "square" => markedSourceTurnBundle R 2

theorem square_cap_contour : operatorContour (right) (left) =
    operatorContour (ports) (Fin.elim0 : Fin 0 → Bool) := by
  funext i
  fin_cases i <;> rfl

/-- The original signed square, with both original old arms read
as inputs and no extra graph edges or scalar multipliers. -/
def initialSignedSquareCap : MarkedRectangularOperator R (ports) Fin.elim0 (currents) 0 where
  gadget := square_cap_contour ▸ (square).gadget
  entry i := by
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    fin_cases i
    · change R.CurrentNeutral false ((square).gadget.portCurrent (1 : Fin 2) + -((2 : ℕ) : R.PortCurrent))
      have current := (square).exit 0
      rw [show Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) from Fin.ext rfl,sub_eq_add_neg] at current
      exact current
    · exact (square).entry 0
  exit i := i.elim0

end SymPlGH.TwoSorted
