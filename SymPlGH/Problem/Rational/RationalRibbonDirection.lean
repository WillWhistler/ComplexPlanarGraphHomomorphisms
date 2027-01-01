module

public import SymPlGH.Problem.Measured.MeasuredRibbonTransportDirection
public import SymPlGH.Problem.Numbered.NumberedRationalChordCell

/-!
# Read a transverse ribbon crossing in a rational chart

The original forward input and the approaching leg have marked
positions relative to the ribbon axis. Two exact sign tests compare
those positions and choose the forward or reflected traversal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

private abbrev P := prodBitEncoding ratBitEncoding ratBitEncoding
private abbrev Axis := rationalSweptSegmentEncoding
private abbrev B := boolBitEncoding

end SymPlGH.Source

namespace PlanarHom.MultiGraph

open Set Polygonal SymPlGH.Source

/-- The strict half-planes on the two sides of the measured axis.
The axis points belong to neither side. -/
def rationalRibbonChartSide (chart : Plane ≃ₜ Plane) (axis : RationalSweptSegment) (positive : Bool) : Set Plane :=
  {p | let d := cross (rationalPointInPlane axis.2-rationalPointInPlane axis.1)
                  (chart.symm p-rationalPointInPlane axis.1)
       if positive then 0 < d else d < 0}

end PlanarHom.MultiGraph
