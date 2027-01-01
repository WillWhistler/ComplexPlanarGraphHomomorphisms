module

public import SymPlGH.Bridge.Challenge.ChallengeVertex
public import SymPlGH.Bridge.Gadget.GadgetCanonicalHostMachine

/-!
# False-side ports of a canonical closed shape

The direct closed-shape constructor preserves each source left row and
reverses its local physical port order. This gives the typed port map
needed to compare the source edge numbering with recovered edge names.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- The false-side port of an edge of a canonical closed shape. -/
def canonicalFalsePort
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    RowPort code.left →
      (closedShape code hleft hright).SidePort
        (fun vertex => (closedVertexLabel code vertex).1) false
  | ⟨vertex, port⟩ =>
      ⟨⟨Fin.castAdd code.right.length vertex, by simp⟩,
        Fin.cast (by simp [closedShape, ShapeCode.closedMatching,
          closedVertexArity]) (Fin.rev port)⟩

end SymPlGH.Bridge
