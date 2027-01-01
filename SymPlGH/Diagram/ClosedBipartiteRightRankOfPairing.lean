module

public import SymPlGH.Diagram.ClosedBipartitePorts

/-!
# Right edge rank from the actual paired left port

This exposes the defining property of the right-side rank without
unfolding the finite matching search at each client site.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- In a closed bipartite code, a right port paired with a left port has right edge number equal to
    the left edge number of that left port. -/
theorem rightEdgeNumbering_of_pairing
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.vertexCount → Bool)
    (hclosed : code.boundaryCount = 0)
    (hbipartite : code.IsBipartite colour)
    (right : code.SidePort colour true)
    (left : code.SidePort colour false)
    (hpair : code.pairing (code.sidePortFlag colour true right) =
      code.sidePortFlag colour false left) :
    (code.rightEdgeNumbering hwell colour hclosed hbipartite) right =
      (code.leftEdgeNumbering colour) left := by
  have hmatched :
      code.pairedFalsePort hwell colour hclosed hbipartite right =
        left := by
    apply code.sidePortFlag_injective hwell colour false
    exact (code.pairing_pairedFalsePort hwell colour hclosed
      hbipartite right).symm.trans hpair
  change (code.leftEdgeNumbering colour)
    (code.pairedFalsePort hwell colour hclosed hbipartite right) = _
  rw [hmatched]

end SymPlGH.Diagram.ShapeCode
