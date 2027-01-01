module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpider
public import SymPlGH.Bridge.Group.GroupActualInversionCircleFree

/-!
# Free circles in fixed Boolean copy spiders

The unary seed, equality connector, and ternary copy are selected
corollas. Every subsequent gluing consumes vertex-ended boundary ports,
so the recursively grown copy tree has no free circles.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

/-- The unary boundary has no circles. -/
theorem BooleanFiniteCopyResource.unaryBoundary_circles :
    (resource.unaryBoundary palette).gadget.shape.circles = 0 := by
  change ((PaletteFormalBoundary.paletteCorollaBoundary palette false
    resource.unary).castPortCount resource.unaryArity).gadget.shape.circles = 0
  exact (PaletteFormalBoundary.castPortCount_circles
    (PaletteFormalBoundary.paletteCorollaBoundary palette false
      resource.unary) resource.unaryArity).trans
    (PaletteFormalBoundary.paletteCorollaBoundary_circles
      false resource.unary)

/-- The ternary boundary has no circles. -/
theorem BooleanFiniteCopyResource.ternaryBoundary_circles :
    (resource.ternaryBoundary palette).gadget.shape.circles = 0 := by
  change ((PaletteFormalBoundary.paletteCorollaBoundary palette false
    resource.ternary).castPortCount resource.ternaryArity).gadget.shape.circles = 0
  exact (PaletteFormalBoundary.castPortCount_circles
    (PaletteFormalBoundary.paletteCorollaBoundary palette false
      resource.ternary) resource.ternaryArity).trans
    (PaletteFormalBoundary.paletteCorollaBoundary_circles
      false resource.ternary)

/-- The pair boundary has no circles. -/
theorem BooleanFiniteCopyResource.pairBoundary_circles :
    (resource.pairBoundary palette).gadget.shape.circles = 0 := by
  change ((PaletteFormalBoundary.paletteCorollaBoundary palette true
    resource.pair).castPortCount resource.pairArity).gadget.shape.circles = 0
  exact (PaletteFormalBoundary.castPortCount_circles
    (PaletteFormalBoundary.paletteCorollaBoundary palette true
      resource.pair) resource.pairArity).trans
    (PaletteFormalBoundary.paletteCorollaBoundary_circles
      true resource.pair)

/-- The fork boundary has no closed circles. -/
theorem BooleanFiniteCopyResource.forkBoundary_circles :
    (resource.forkBoundary palette).gadget.shape.circles = 0 := by
  unfold BooleanFiniteCopyResource.forkBoundary
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded]
  · rw [PaletteFormalBoundary.juxtapose_circles,
      resource.pairBoundary_circles palette,
      resource.ternaryBoundary_circles palette]
  · exact PaletteFormalBoundary.juxtapose_boundaryVertexEnded
      _ _
      (resource.pairBoundary palette).uniform_boundaryVertexEnded
      (resource.ternaryBoundary palette).uniform_boundaryVertexEnded

/-- Every boundary point of the fork boundary ends at a vertex. -/
theorem BooleanFiniteCopyResource.forkBoundary_boundaryVertexEnded :
    (resource.forkBoundary palette).gadget.shape.BoundaryVertexEnded := by
  unfold BooleanFiniteCopyResource.forkBoundary
  apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
  exact PaletteFormalBoundary.juxtapose_boundaryVertexEnded
    _ _
    (resource.pairBoundary palette).uniform_boundaryVertexEnded
    (resource.ternaryBoundary palette).uniform_boundaryVertexEnded

set_option maxHeartbeats 500000 in
/-- A step boundary has the circles of the old boundary. -/
theorem BooleanFiniteCopyResource.stepBoundary_circles
    (n : ℕ)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => true)) :
    (stepBoundary palette resource n old).gadget.shape.circles =
      old.gadget.shape.circles := by
  calc
    (stepBoundary palette resource n old).gadget.shape.circles =
        (stepOpen palette resource n old).gadget.shape.circles := by
      unfold stepBoundary
      rw [PaletteFormalBoundary.relabelColour_circles,
        PaletteFormalBoundary.castPortCount_circles]
    _ = (old.juxtapose (resource.forkBoundary palette)).gadget.shape.circles := by
      unfold stepOpen
      apply PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
      exact PaletteFormalBoundary.juxtapose_boundaryVertexEnded
        _ _ old.uniform_boundaryVertexEnded
        (resource.forkBoundary_boundaryVertexEnded palette)
    _ = old.gadget.shape.circles := by
      rw [PaletteFormalBoundary.juxtapose_circles,
        resource.forkBoundary_circles palette]
      omega

/-- The copy spider of every degree has no closed circles. -/
theorem BooleanFiniteCopyResource.spider_circles (degree : ℕ) :
    (spider palette resource degree).gadget.shape.circles = 0 := by
  induction degree with
  | zero =>
      exact resource.unaryBoundary_circles palette
  | succ n ih =>
      change ((stepBoundary palette resource n
        (spider palette resource n)).castPortCount
          (by omega)).gadget.shape.circles = 0
      rw [PaletteFormalBoundary.castPortCount_circles,
        resource.stepBoundary_circles palette n]
      exact ih

end SymPlGH.Bridge
