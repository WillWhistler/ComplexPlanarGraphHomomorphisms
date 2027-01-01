module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterSourceProgram
public import SymPlGH.Bridge.PartitionLoopLabelledActualRightBoundary
public import SymPlGH.Bridge.Group.GroupActualInversionCircleFree
public import SymPlGH.Diagram.OrderedGadgetSeriesCircles

/-!
# Exact labelled realization of the paid right starter

The paid program prints the complete signature-valued physical
gadget. Its erased actualness proof supplies a particular palette labelling.
This file exposes that labelling as a checked, separate labelled input for
the subsequent pair action. A paid printer for the label bytes is a distinct
obligation; it must carry the fixed generator and transfer labels rather than
recovering them from signature equality.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
variable {K : Type} [Field K]

/-- The circles of the raw right starter boundary are those of the generator plus those of the
    input. -/
theorem actualWidthOneRightStarterRawBoundary_circles
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (input : ActualWidthOneMixedOperator palette) :
    (actualWidthOneRightStarterRawBoundary palette G input).gadget.shape.circles =
      G.gadget.shape.circles + input.gadget.shape.circles := by
  unfold actualWidthOneRightStarterRawBoundary
  rw [PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.rotate_circles]
  unfold PaletteFormalBoundary.closeAdjacentCanonical
  rw [PaletteFormalBoundary.relabelColour_circles]
  change (G.rotate.gadget.series input.boundary.rotate.gadget).shape.circles = _
  rw [OrderedGadget.series_circles]
  rw [PaletteFormalBoundary.rotate_circles G,
    PaletteFormalBoundary.rotate_circles input.boundary,
    ActualWidthOneMixedOperator.boundary_gadget]

/-- The circles of the gadget printed by the right starter power program are those of `G` plus
    those of the power gadget. -/
theorem actualWidthOneRightStarterPowerProgram_circles
    (palette : Palette K 2)
    (G : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (signatureEncoding : (arity : ℕ) → BitEncoding (Signature K 2 arity))
    (entry : ActualPaletteFixedWidthOperator palette 1)
    (markers : List Unit) :
    ((actualWidthOneRightStarterPowerProgram palette G signatureEncoding
      entry).run markers).val.shape.circles =
      G.gadget.shape.circles +
        ((actualFixedPowerWidthOneProgram palette signatureEncoding entry).run
          markers).gadget.shape.circles := by
  change
    ((actualWidthOneRightStarterCodeProgram palette G signatureEncoding).run
      ((actualFixedPowerWidthOneProgram palette signatureEncoding entry).run
        markers)).val.shape.circles = _
  rw [actualWidthOneRightStarterCodeProgram_run_val]
  exact actualWidthOneRightStarterRawBoundary_circles palette G _

end SymPlGH.Bridge
