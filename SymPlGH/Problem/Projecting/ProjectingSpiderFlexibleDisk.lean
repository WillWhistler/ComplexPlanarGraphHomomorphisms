module

public import SymPlGH.Problem.Projecting.ProjectingSpiderFlexibleStrip
public import SymPlGH.Problem.Projecting.ProjectingSpiderLocalDisk

/-!
# A projecting-spider disk with prescribed ordered ports

The physical triangle chain can be placed at any strictly increasing list
of finite boundary heights. The reflected Cayley map sends those ports to
the corresponding points on the unit circle. The resulting drawing glues
to an exterior graph that uses the same boundary points.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement PlanarHom.RadialPottsAssemblyGeometry unitInterval

noncomputable section

variable (k : ℕ) (height : Fin k → ℝ) (hheight : StrictMono height)

/-- Disk drawing with the exact prescribed boundary positions. -/
def flexibleDiskDrawing :
    PlanarHom.MultiGraph.PlaneDrawing
      (toPlanarHomGraph (localStripGraph k)) := by
  let D := toPlanarHomDrawing (flexibleStripDrawing k height hheight)
  apply D.mapMirrorDisk
  · intro v
    cases v <;> simp [D, toPlanarHomDrawing, flexibleStripDrawing,
      flexibleStripPoint]
  · intro e t
    change (flexibleStripCurve k height e t).1 ≤ 0
    rw [flexibleStripCurve_x]
    exact localStripCurve_x_nonpos k e t

/-- Port `p` of the flexible disk drawing lies on the unit circle at height `height p`. -/
theorem flexibleDiskDrawing_port (p : Fin k) :
    (flexibleDiskDrawing k height hheight).point (.inl p) =
      diskMap (0, height p) := by
  simp [flexibleDiskDrawing, PlanarHom.MultiGraph.PlaneDrawing.mapMirrorDisk,
    toPlanarHomDrawing, flexibleStripDrawing, flexibleStripPoint, mirrorDisk]

/-- Private vertices of the flexible disk drawing lie inside the unit disk. -/
theorem flexibleDiskDrawing_private_inside (w : Fin (k - 1)) :
    ((flexibleDiskDrawing k height hheight).point (.inr w)).1 ^ 2 +
      ((flexibleDiskDrawing k height hheight).point (.inr w)).2 ^ 2 < 1 := by
  apply mirrorDisk_interior
  change (flexibleStripPoint k height (.inr w)).1 < 0
  norm_num [flexibleStripPoint]

/-- Edge interiors of the flexible disk drawing lie inside the unit disk. -/
theorem flexibleDiskDrawing_curve_inside (e : LocalStripEdge k) (t : I)
    (ht : Inside t) :
    ((flexibleDiskDrawing k height hheight).curve e t).1 ^ 2 +
      ((flexibleDiskDrawing k height hheight).curve e t).2 ^ 2 < 1 := by
  exact mirrorDisk_interior _ (flexibleStripCurve_left k height e t ht)

end
end SymPlGH.ProjectingSpider
