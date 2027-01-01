module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3Planarity
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3BlockSize
public import PlanarHom.PlanarFaces

/-!
# Outer-face geometry of the first capped XZZ block

The first capped block contains one literal Fig. 3 device, its initial
anchor, and the Fig. 2 two-track cap. Both exposed degree-one terminals
lie on the boundary of the same unbounded face in an integer straight
drawing. This is the base case of a variable-length strip
certificate; no assertion about longer blocks is made here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.IntegerStraightDrawing

/-- Rotate the device so its left/right corners become a vertical strip.
The top and bottom cap hubs lie above and below the strip, while both
leaf terminals lie on the left boundary. -/
def xzzFig3SBlockZeroPoint :
    Bool ⊕ XZZCapInternal (XZZFig3MainInternal 0) → Point
  | .inl false => (6, 0)
  | .inl true => (-6, 0)
  | .inr (.inl old) =>
      let p := xzzFig3Point (xzzFourSwapVertex old)
      (p.2, p.1 + 5)
  | .inr (.inr false) => (5, 5)
  | .inr (.inr true) => (-5, 5)

set_option maxHeartbeats 2000000 in
/-- The actual 25-edge first block has a crossing-free straight drawing. -/
theorem xzz_fig3_s_block_zero_straight_certificate :
    Certificate (xzzFig3SBlock 0) xzzFig3SBlockZeroPoint where
  injective := by decide +kernel
  nondegenerate := by decide +kernel
  separated := by
    dsimp only [XZZCapEdges, XZZFig3MainEdges, XZZIteratedEdges]
    decide +kernel
  avoids := by decide +kernel

end SymPlGH.Bridge
