module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3Device
public import PlanarHom.IntegerStraightDrawing

/-!
# A plane drawing of the literal XZZ Fig. 3 device

The integer coordinates preserve the straight-line layout in the
published figure.  Every edge-pair separation and vertex-avoidance
condition is checked by exact integer arithmetic.  The certificate
constructs an actual continuous plane drawing of the graph whose
sixteen cover counts are proved in the device module.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.IntegerStraightDrawing

def xzzFig3TerminalPoint : Bool × Fin 2 → Point
  | (false, port) => ![(3, 3), (3, -3)] port
  | (true, port) => ![(-3, 3), (-3, -3)] port

/-- The published four-port drawing on a small integer grid.
The internal order is `T,B,A,C,LT,RT,LB,RB,MT,MB`. -/
def xzzFig3Point : (Bool × Fin 2) ⊕ Fin 10 → Point :=
  Sum.elim xzzFig3TerminalPoint
    ![(0, 3), (0, -3), (0, 2), (0, -2),
      (-1, 1), (1, 1), (-1, -1), (1, -1),
      (0, 1), (0, -1)]

end SymPlGH.Bridge
