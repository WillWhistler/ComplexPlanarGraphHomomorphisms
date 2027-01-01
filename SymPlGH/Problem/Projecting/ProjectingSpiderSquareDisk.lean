module

public import PlanarHom.PlaneDiskSquareMap
public import SymPlGH.Problem.Projecting.ProjectingSpiderFlexibleDisk
public import PlanarHom.PlaneDrawingPolePlacement
public import Mathlib.Tactic

/-!
# Projecting-spider disk in a product-norm host ball

The Cayley chart places ordered ports on a Euclidean circle. Radial
rescaling moves that entire plane drawing to the boundary of a product-norm
ball without changing incidence or crossings. Private vertices and open
edge interiors remain strictly inside the host ball.
-/

@[expose] public section

noncomputable section
open Set unitInterval
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart
open PlanarHom.DiskSquareMap

namespace SymPlGH.ProjectingSpider

variable (k : ℕ) (height : Fin k → ℝ) (hheight : StrictMono height)
  (pole : Plane) (hpole : rayLength pole = 1)
  (center : Plane) {r : ℝ} (hr : 0 < r)

/-- Rotate, radially rescale and place the ordered spider disk. -/
def placedSquareFlexibleDiskDrawing :
    PlaneDrawing (PlanarCounting.Statement.toPlanarHomGraph (localStripGraph k)) :=
  (((flexibleDiskDrawing k height hheight).unrotate pole hpole).mapSquareDisk).placeInBall
    center hr

/-- Each port of the placed square flexible disk drawing is the image of its disk point under the
    square and ball placement maps. -/
theorem placedSquareFlexibleDiskDrawing_port (i : Fin k) :
    (placedSquareFlexibleDiskDrawing k height hheight pole hpole center hr).point (.inl i) =
      MultiGraph.placeInBall center r
        (squareMap (unrotate pole (diskMap (0, height i)))) := by
  change MultiGraph.placeInBall center r
      (squareMap (unrotate pole ((flexibleDiskDrawing k height hheight).point (.inl i)))) = _
  rw [flexibleDiskDrawing_port]

/-- Private vertices of the placed disk drawing lie within distance `r` of the centre. -/
theorem placedSquareFlexibleDiskDrawing_private_inside (i : Fin (k - 1)) :
    dist ((placedSquareFlexibleDiskDrawing k height hheight pole hpole center hr).point (.inr i))
      center < r := by
  change dist (MultiGraph.placeInBall center r
      (squareMap (unrotate pole ((flexibleDiskDrawing k height hheight).point (.inr i)))))
      center < r
  rw [dist_placeInBall_center center _ hr.le, norm_squareMap,
    unrotate_rayLength hpole]
  have h := flexibleDiskDrawing_private_inside k height hheight i
  have hsq := rayLength_sq ((flexibleDiskDrawing k height hheight).point (.inr i))
  have hnon := rayLength_nonneg ((flexibleDiskDrawing k height hheight).point (.inr i))
  nlinarith

/-- Edge interiors of the placed disk drawing lie within distance `r` of the centre. -/
theorem placedSquareFlexibleDiskDrawing_curve_inside (e : LocalStripEdge k) (t : I)
    (ht : Inside t) :
    dist ((placedSquareFlexibleDiskDrawing k height hheight pole hpole center hr).curve e t)
      center < r := by
  change dist (MultiGraph.placeInBall center r
      (squareMap (unrotate pole ((flexibleDiskDrawing k height hheight).curve e t))))
      center < r
  rw [dist_placeInBall_center center _ hr.le, norm_squareMap,
    unrotate_rayLength hpole]
  have h := flexibleDiskDrawing_curve_inside k height hheight e t ht
  have hsq := rayLength_sq ((flexibleDiskDrawing k height hheight).curve e t)
  have hnon := rayLength_nonneg ((flexibleDiskDrawing k height hheight).curve e t)
  nlinarith

end SymPlGH.ProjectingSpider
