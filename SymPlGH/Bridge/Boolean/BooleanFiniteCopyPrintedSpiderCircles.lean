module

public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpider
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpiderCircles
public import SymPlGH.Diagram.OrderedGadgetCircleFreeBoundary

/-!
# Free circles in printed Boolean copy spiders

The positive-head fork writer closes two vertex-ended ports. The
closed pair cannot create an isolated loop, so the printed tree has
the same zero-circle property as the semantic copy spider.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

/-- A printed copy step adds no circles. -/
theorem printedCopyStep_circles (a : ℕ) (ha : 0 < a)
    (old : PaletteFormalBoundary palette
      (fun _ : Fin (a + 1) => true)) :
    (printedCopyStep palette resource a ha old).gadget.shape.circles =
      old.gadget.shape.circles := by
  unfold printedCopyStep lastFirstPositiveNegativeJoin
  rw [PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.relabelColour_circles]
  unfold PaletteFormalBoundary.closeMiddleCanonical
  rw [
    PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded]
  · rw [PaletteFormalBoundary.relabelColour_circles,
      PaletteFormalBoundary.castPortCount_circles,
      PaletteFormalBoundary.juxtapose_circles,
      PaletteFormalBoundary.relabelColour_circles,
      PaletteFormalBoundary.relabelColour_circles,
      resource.forkBoundary_circles palette]
    omega
  · apply PaletteFormalBoundary.relabelColour_boundaryVertexEnded
    apply SymPlGH.Diagram.OrderedGadget.castPortCount_boundaryVertexEnded
    apply PaletteFormalBoundary.juxtapose_boundaryVertexEnded
    · exact PaletteFormalBoundary.relabelColour_boundaryVertexEnded
        old _ old.uniform_boundaryVertexEnded
    · exact PaletteFormalBoundary.relabelColour_boundaryVertexEnded
        (resource.forkBoundary palette) _
        (resource.forkBoundary_boundaryVertexEnded palette)

/-- The printed copy spider has no closed circles. -/
theorem printedCopySpider_circles (degree : ℕ) :
    (printedCopySpider palette resource degree).gadget.shape.circles = 0 := by
  induction degree using Nat.twoStepInduction with
  | zero =>
      simpa only [printedCopySpider_zero] using
        resource.spider_circles palette 0
  | one =>
      simpa only [printedCopySpider_one] using
        resource.spider_circles palette 1
  | more n _ ih =>
      rw [printedCopySpider_more,
        PaletteFormalBoundary.castUniform_circles,
        printedCopyStep_circles]
      exact ih

end SymPlGH.Bridge
