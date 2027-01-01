module

public import SymPlGH.Problem.Marked.MarkedRightSchurPower
public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteBody

/-!
# Positive Schur powers at a left checkerboard work current

The ordered parallel construction on the opposite shore transports
back to the left without changing the pins. Each positive power
retains its copies even when the resulting work current is zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.FieldReaderCycle

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {grade : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable (G : MarkedRectangularOperator R one[false] one[false] one[grade] one[grade])

def exchangedSchurWire (n : ℕ) := rightLineSchurPower G.swapShores n

/-- Use `n+1` actual copies of the same ordered wire. -/
def checkerboardPoweredLeftWire (n : ℕ) : MarkedRectangularOperator R one[false] one[false]
    one[checkerboardWorkCurrent grade n] one[checkerboardWorkCurrent grade n] where
  gadget := (exchangedSchurWire G n).swapShores.gadget
  entry i := by
    rw [checkerboardWorkCurrent_eq]
    exact (exchangedSchurWire G n).swapShores.entry i
  exit i := by
    rw [checkerboardWorkCurrent_eq]
    exact (exchangedSchurWire G n).swapShores.exit i

/-- The retyped port currents leave the full coordinate table
as the positive entrywise power of the original wire. -/
theorem checkerboardPoweredLeftWire_table (n : ℕ) (x z : Fin 1 → Fin l ⊕ Fin r) :
    (checkerboardPoweredLeftWire G n).table x z = G.table x z ^ (n+1) := by
  have cancel (pins : Fin 1 → Fin l ⊕ Fin r) : Sum.swap ∘ (Sum.swap ∘ pins) = pins := by
    funext i
    exact Sum.swap_swap (pins i)
  let power := exchangedSchurWire G n
  have read := power.table_swapShores (Sum.swap ∘ x) (Sum.swap ∘ z)
  rw [cancel x,cancel z] at read
  change power.swapShores.table x z = _
  rw [read]
  change (rightLineSchurPower G.swapShores n).table (Sum.swap ∘ x) (Sum.swap ∘ z) = _
  rw [rightLineSchurPower_table,G.table_swapShores]
  rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
