module

public import SymPlGH.Problem.Projecting.ProjectingSpiderLocalStrip
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.PlaneDrawingMirrorDisk
public import PlanarHom.PlaneDrawingTwoPrivateBoundaryGluing

/-!
# A projecting-spider chain inside a disk

The reflected Cayley chart sends the explicit strip into the unit disk.
Its `k` ports lie on the circle at the named heights, while every private
triangle vertex and every open edge interior lies strictly inside.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement PlanarHom.RadialPottsAssemblyGeometry unitInterval

noncomputable section

variable (k : ℕ)

/-- Local strip points have nonpositive first coordinate. -/
theorem localStripPoint_x_nonpos (v : LocalStripVertex k) :
    (localStripPoint k v).1 ≤ 0 := by
  cases v <;> simp [localStripPoint]

/-- Local strip curves lie in the closed left half plane. -/
theorem localStripCurve_x_nonpos (e : LocalStripEdge k) (t : I) :
    (localStripCurve k e t).1 ≤ 0 := by
  by_cases h0 : t = 0
  · rw [h0, localStripCurve_zero]
    exact localStripPoint_x_nonpos k _
  by_cases h1 : t = 1
  · rw [h1, localStripCurve_one]
    exact localStripPoint_x_nonpos k _
  have ht : Inside t := by
    constructor
    · exact lt_of_le_of_ne t.2.1 (fun h => h0 (Subtype.ext h.symm))
    · exact lt_of_le_of_ne t.2.2 (fun h => h1 (Subtype.ext h))
  exact (localStripCurve_left k e t ht).le

end
end SymPlGH.ProjectingSpider
