module

public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Diagram.OrderedGadgetOperatorFamily
public import SymPlGH.Diagram.OrderedGadgetTraceAll
/-!
# Actual closed traces of an arbitrary square palette gadget

An actual ordered square gadget can be composed vertically any number
of times and closed across all wires. The resulting planar closed
gadget has exactly the trace of the corresponding operator-matrix
power. This is the physical trace route for a selected actual binary. That the
selected matrix of the tagged-coupon compiler is such an actual square gadget,
or has an equivalent cyclic-channel expansion, is not part of this file.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open scoped Matrix BigOperators

variable {K : Type} [Field K] {d width : ℕ}
variable {palette : Palette K d}

/-- Literal vertical power of one actual square source. The zero power
is the physical identity on the same ordered boundary cable. -/
def actualSquarePowerGadget
    (gadget : OrderedGadget K d (width + width)) :
    (m : ℕ) → OrderedGadget K d (width + width)
  | 0 => OrderedGadget.identity K d width
  | m + 1 =>
      (actualSquarePowerGadget gadget m).rectangularVerticalCompose gadget

/-- Complete planar closure of the physical vertical power. -/
def actualSquareClosedPowerTrace
    (gadget : OrderedGadget K d (width + width))
    (m : ℕ) : OrderedGadget K d 0 :=
  (actualSquarePowerGadget gadget m).traceAll width

end SymPlGH.Bridge
