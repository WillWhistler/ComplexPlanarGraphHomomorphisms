module

public import SymPlGH.Bridge.Palette.PaletteUniformMiddleCap
public import SymPlGH.Bridge.EvenFullCrossingCapColours
public import Mathlib.Logic.Equiv.Fin.Basic
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
/-!
# Exact value of an actual adjacent sigma-cap attachment

The assignment below follows the two physical block rotations and the
two-wire nested closure. Its index formula is kept literal so that
repeated cap constructions can identify the final four ports
without appealing to a drawing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH Statement Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- The same inserted boundary word in direct original port
coordinates. The adjacent pair is `(second, first)` because planar
middle gluing reverses the host interface. -/
def adjacentPairAssignment
    (front suffix : ℕ)
    (assignment : Fin (front + suffix) → Domain d)
    (first second : Domain d) :
    Fin (front + 2 + suffix) → Domain d :=
  fun port =>
    if h : port.val < front then
      assignment ⟨port.val, by omega⟩
    else if hfirst : port.val = front then second
    else if hsecond : port.val = front + 1 then first
    else assignment ⟨port.val - 2, by
      have := port.isLt
      omega⟩

namespace PaletteFormalBoundary

end PaletteFormalBoundary
end SymPlGH.Bridge
