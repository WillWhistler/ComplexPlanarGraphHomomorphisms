module

public import SymPlGH.Problem.TransverseRimParity
public import SymPlGH.Problem.Rational.RationalSweptCrossingRoster
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.ClosedDiskFamilies
public import SymPlGH.Problem.Swept.SweptOrderedCrossings
public import SymPlGH.Problem.Swept.SweptCellOriginalPieces
/-!
# The exact rational probe reads the side of a placed point

The probe is a single original edge from the exterior. The finite
rational chart names its contacts with the actual selected rim.
Each contact occurs in the original subdivision exactly once.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set unitInterval PlaneDrawing RibbonDrawing SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured
open scoped Classical BigOperators

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {C W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart C (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart C boundary} (M : old.SweptWindowSubdivision gates W)

variable (oldEndpoints : old.EndpointMeetings) (gateEndpoints : gates.EndpointMeetings)
  (cover : frontier (homeomorphicClosedDisk W) ⊆ ⋃ b, boundary b)
  (onRim : ∀ b, boundary b ⊆ frontier (homeomorphicClosedDisk W))

/-- Intersect the two framed segment rows and return the parity of the
literal successful pairs. -/
def rationalMeasuredProbeProgram :
    Program (List RationalNamedSweepSegment × List RationalNamedSweepSegment) Bool
      (prodBitEncoding (listBitEncoding rationalNamedSweepSegmentEncoding)
        (listBitEncoding rationalNamedSweepSegmentEncoding)) boolBitEncoding :=
  OrderedEdgeCuts.rationalProbeEndSideProgram.comp rationalNamedSweepContactsProgram

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
