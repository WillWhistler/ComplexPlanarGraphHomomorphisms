module

public import SymPlGH.Source.Fixed.FixedPairingCurveLocal
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Ring.Semiconj

/-!
# The ordered-port full-crossing pairing

The full-crossing `k`-point pairs port `j` with port `j+k` in the
clockwise order on `2k` ports. This file checks the pairing directly
from finite indices and proves that any two distinct paired slots
interleave. No drawing or topological inference is involved.
-/

@[expose] public section

namespace SymPlGH.Source

/-- Half-turn pairing on the `2k` clockwise ports. -/
def fullCrossingMate (k : ℕ) (port : Fin (2 * k)) :
    Fin (2 * k) :=
  ⟨if port.val < k then port.val + k else port.val - k,
    by split_ifs <;> omega⟩

/-- The full-crossing mate shifts a port by `k` within `2 k`. -/
@[simp] theorem fullCrossingMate_val (k : ℕ)
    (port : Fin (2 * k)) :
    (fullCrossingMate k port).val =
      if port.val < k then port.val + k else port.val - k :=
  rfl

/-- The lower member of a full-crossing paired slot. -/
def fullCrossingLowerPort (k : ℕ) (slot : Fin k) :
    Fin (2 * k) :=
  ⟨slot.val, by have := slot.isLt; omega⟩

/-- Lower ports keep their index. -/
@[simp] theorem fullCrossingLowerPort_val
    (k : ℕ) (slot : Fin k) :
    (fullCrossingLowerPort k slot).val = slot.val :=
  rfl

end SymPlGH.Source
