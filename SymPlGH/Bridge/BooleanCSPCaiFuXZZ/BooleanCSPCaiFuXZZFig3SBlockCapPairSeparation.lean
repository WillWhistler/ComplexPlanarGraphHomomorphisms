module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockCapSpokeSeparation

/-! Pairwise interior separation of the six literal cap edges, uniformly
in the number of Fig. 3 devices in the main strip. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.IntegerStraightDrawing

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
/-- Distinct cap edges of the `S` block are separated in the drawing. -/
theorem xzzFig3SBlock_cap_cap_separated (n : ℕ)
    (first second : (Bool × Fin 2) ⊕ Bool) (hne : first ≠ second) :
    Separated
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr first)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr first)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr second)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr second))) := by
  fin_cases first <;> fin_cases second <;>
    simp_all [xzzFig3SBlock, xzzFourCap, xzzFig3SBlockStripPoint,
      (xzzFig3MainStripPoint_corners n 0).1,
      (xzzFig3MainStripPoint_corners n 0).2,
      (xzzFig3MainStripPoint_corners n 1).1,
      (xzzFig3MainStripPoint_corners n 1).2,
      Separated, sameSide, orient, coordinateSeparate] <;> omega

end SymPlGH.Bridge
