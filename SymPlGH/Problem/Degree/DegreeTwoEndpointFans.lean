module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoHostControls
public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay
public import SymPlGH.Problem.Live.LiveRootContourOrbit
public import SymPlGH.Problem.Degree.DegreeTwoPhysicalVisits
public import SymPlGH.Problem.DecoratedRootSplice

/-!
# The two physical root fans at a numbered degree-two cut

The incoming and following flags select separate old COPY contours.
Cut each contour after its own flag. Only decoder ports and black
corner flags remain in the original order of that contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

abbrev N_degreeTwoEndpointFans := natBitEncoding
abbrev DegreeTwoEndpointFans.Slot := physicalRootPortBits
open DegreeTwoEndpointFans
abbrev Row_degreeTwoEndpointFans := listBitEncoding Slot
abbrev DegreeTwoEndpointFans.Step := fieldedCheckerboardStepBits
abbrev DegreeTwoEndpointFans.Clock := prodBitEncoding Step rootRosterBits
abbrev Input_degreeTwoEndpointFans := prodBitEncoding Clock N_degreeTwoEndpointFans

/-- Read the old contour and physical fan at the selected original
flag. The step supplies the exact black incidence names. -/
def degreeTwoEndpointFanProgram : Program ((FieldedCheckerboardStep × RootRoster) × ℕ)
    (List DecoratedRootSlot × List DecoratedRootSlot) Input_degreeTwoEndpointFans (prodBitEncoding Row_degreeTwoEndpointFans Row_degreeTwoEndpointFans) := by
  let clock := projectFirst Clock N_degreeTwoEndpointFans
  let request := projectSecond Clock N_degreeTwoEndpointFans
  let flag := (constant Input_degreeTwoEndpointFans boolBitEncoding false).fanout request
  let contours := (projectSecond Step rootRosterBits).comp clock
  let old := (rootWordContainingPortProgram Slot).comp (flag.fanout contours)
  let boundary := (degreeTwoPhysicalVisitsProgram Slot).comp (old.fanout flag)
  let table := numericCheckerboardScheduleStateBits
  let corners := listBitEncoding physicalCornerTurnRowBits
  let move := prodBitEncoding (optionBitEncoding numericCheckerboardPhysicalMoveBits) table
  let step := (projectFirst Step rootRosterBits).comp clock
  let rows := ((projectSecond table corners).comp (projectFirst (prodBitEncoding table corners) move)).comp step
  let black := (mapFramedList (projectFirst N_degreeTwoEndpointFans (prodBitEncoding N_degreeTwoEndpointFans N_degreeTwoEndpointFans))).comp rows
  exact old.fanout (physicalVisitsOfRootContourProgram.comp (black.fanout boundary))

attribute [local irreducible] rootWordContainingPortProgram degreeTwoPhysicalVisitsProgram
    physicalVisitsOfRootContourProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev GraphInput := FieldedEvenEdgefulInput R
private abbrev source (x : GraphInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : GraphInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram
  degreeTwoStepFollowingHostProgram degreeTwoStepAnchorProgram degreeTwoEndpointFanProgram

end SymPlGH.Record
