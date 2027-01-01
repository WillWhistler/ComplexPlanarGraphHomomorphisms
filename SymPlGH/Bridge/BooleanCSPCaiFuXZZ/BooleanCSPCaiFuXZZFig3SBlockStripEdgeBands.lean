module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockStripInjective

/-!
# Vertical bands of the recursive XZZ Fig. 3 chain

Every edge of the anchored main chain belongs to the first copied
Fig. 3 band or to one later copied band. This identifies the only
edge pairs that can approach one another in an all-length integer
straight-line certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.IntegerStraightDrawing

/-- The old graph's vertices retain their exact integer positions when
one more Fig. 3 device is appended. -/
theorem xzzFig3MainStripPoint_leftEmbed (n : ℕ)
    (v : (Bool × Fin 2) ⊕ XZZFig3MainInternal n) :
    xzzFig3MainStripPoint (n + 1)
      (xzzFourLeftEmbed (J := Fin 10) v) =
      xzzFig3MainStripPoint n v := by
  rcases v with ⟨side, port⟩ | inner
  · cases side <;> rfl
  · rfl

/-- The appended device is a literal translation by `6*(n+1)` in
the vertical coordinate, including its two left seam vertices. -/
theorem xzzFig3MainStripPoint_rightEmbed (n : ℕ)
    (v : (Bool × Fin 2) ⊕ Fin 10) :
    xzzFig3MainStripPoint (n + 1)
      (xzzFourRightEmbed (I := XZZFig3MainInternal n) v) =
      xzzFig3ShiftUp (6 * (n + 1))
        (xzzFig3SwappedStripPoint v) := by
  rcases v with ⟨side, port⟩ | inner
  · cases side with
    | false => exact xzzFig3MainStripPoint_seam n port
    | true => rfl
  · rfl

end SymPlGH.Bridge
