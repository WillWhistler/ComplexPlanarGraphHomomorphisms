module

public import SymPlGH.Problem.PairedPlacedCapRows
public import SymPlGH.Problem.RoundRedexVertexDisk
public import SymPlGH.Problem.Marked.MarkedRayCyclicOrder
public import SymPlGH.Problem.RimVertexHalfDisks
/-!
# Use the actual radial coordinates to measure the vertex rim

Choosing the disk chart from the radial coordinates preserves
the original disk, cut names and ray parameters. The measured
rim traversal then reads the actual ray of each cap centre.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn RibbonDrawing RadialPottsAssemblyGeometry PlaneOrientation CirclePoleChart

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

namespace ExactDrawingVertexDisk

variable {v : V} {U : Set Plane} (C : ExactDrawingVertexDisk D v U)

def rayAlignedChart : Plane ≃ₜ Plane :=
  (roundVertexDiskChart 0 C.radius_pos).trans C.coordinates.symm

theorem rayAlignedChart_disk :
    homeomorphicClosedDisk C.rayAlignedChart = C.disk := by
  change (fun x : Plane => C.coordinates.symm (roundVertexDiskChart 0 C.radius_pos x)) ''
    Metric.closedBall (0 : Plane) 1 = _
  rw [← image_image (C.coordinates.symm : Plane → Plane) (roundVertexDiskChart 0 C.radius_pos) (Metric.closedBall 0 1)]
  change C.coordinates.symm '' homeomorphicClosedDisk (roundVertexDiskChart 0 C.radius_pos) = _
  rw [homeomorphicClosedDisk_roundVertexDiskChart]
  simp only [sub_zero]
  rw [← C.round,image_image]
  simp

/-- Replace only the disk chart by the one using the given radial
coordinates. The resulting exact vertex disk has the same set and
the same original arms. -/
def rayAligned : ExactDrawingVertexDisk D v U :=
  { C with
    chart := C.rayAlignedChart
    in_neighbourhood := by simpa only [C.rayAlignedChart_disk] using C.in_neighbourhood
    round := by simpa only [C.rayAlignedChart_disk] using C.round
    root_inside := by simpa only [C.rayAlignedChart_disk] using C.root_inside
    arm_before := by simpa only [C.rayAlignedChart_disk] using C.arm_before
    support_exact := by simpa only [C.rayAlignedChart_disk] using C.support_exact
    frontier_exact := by simpa only [C.rayAlignedChart_disk] using C.frontier_exact }

/-- The ray-aligned chart has the same disk. -/
@[simp] theorem rayAligned_disk : C.rayAligned.disk = C.disk :=
  C.rayAlignedChart_disk

/-- The round traversal in the aligned chart uses the same
positive radial coordinates as its actual vertex arms. -/
theorem rayAligned_roundDiskChart_apply (p : Plane) :
    roundDiskChart C.rayAligned.chart p = C.coordinates.symm (C.radius • p) := by
  change C.coordinates.symm (0 + C.radius • (DiskSquareMap.squareHomeomorph.symm
    (DiskSquareMap.squareHomeomorph p))) = _
  rw [Homeomorph.symm_apply_apply,zero_add]

/-- A named measured cap centre has exactly the actual original
ray direction in the aligned chart. -/
theorem rayAligned_direction_of_centreRead (a : {a : Dart E // (G.dartPair a).1 = v})
    (base : Circle) (t : I)
    (read : roundRimTraversal C.rayAligned.chart base t = D.dartPath a.val (C.cut a)) :
    Complex.equivRealProdCLM.symm (C.direction a) = (base * Circle.exp (2 * Real.pi * (t : ℝ)) : Circle) := by
  let w : Circle := base * Circle.exp (2 * Real.pi * (t : ℝ))
  let p : Plane := Complex.equivRealProdCLM (w : ℂ)
  have atAngle : C.coordinates (roundRimTraversal C.rayAligned.chart base t) = C.radius • p := by
    change C.coordinates (roundDiskChart C.rayAligned.chart p) = _
    rw [C.rayAligned_roundDiskChart_apply,Homeomorph.apply_symm_apply]
  have atArm := C.arm_exact a (1 : I)
  rw [middleParameter_one] at atArm
  change C.coordinates (D.dartPath a.val (C.cut a)) = (C.radius * (1 : ℝ)) • C.direction a at atArm
  rw [mul_one] at atArm
  have scale : C.radius • C.direction a = C.radius • p := atArm.symm.trans
    ((congrArg C.coordinates read).symm.trans atAngle)
  have dir : C.direction a = p := by
    have cancel := congrArg (fun y : Plane => C.radius⁻¹ • y) scale
    rwa [smul_smul,smul_smul,inv_mul_cancel₀ C.radius_pos.ne',one_smul,one_smul] at cancel
  rw [dir]
  exact Complex.equivRealProdCLM.symm_apply_apply (w : ℂ)

end ExactDrawingVertexDisk

/-- The measured cap clocks of actual placed strips in aligned
charts are the exact complex directions of the radial star. -/
theorem rayAligned_placedRibbonCapCentre {U : V → Set Plane}
    (C : ∀ v, ExactDrawingVertexDisk D v (U v)) {R : E → Set Plane}
    (S : ∀ e, ExactDrawingEdgeStrip (fun v => (C v).rayAligned) e (R e)) (v : V)
    (row : NumberedRimCapMeasure (C v).rayAligned.chart (outgoingRibbonCap S v))
    (a : {a : Dart E // (G.dartPair a).1 = v}) :
    Complex.equivRealProdCLM.symm ((C v).rayAligned.direction a) =
      (row.base * Circle.exp (2 * Real.pi * (row.labelCentre a : ℝ)) : Circle) :=
  (C v).rayAligned_direction_of_centreRead a row.base (row.labelCentre a) (placedRibbonCapCentre_read S v row a)

end PlanarHom.MultiGraph.PlaneDrawing
