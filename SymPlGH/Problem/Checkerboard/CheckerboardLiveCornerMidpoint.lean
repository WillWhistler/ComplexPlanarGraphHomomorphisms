module

public import SymPlGH.Problem.Measured.MeasuredCornerGap
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PlanarNeighborhoods
public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import Mathlib.Topology.Order.DenselyOrdered
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackGraph
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation

/-!
# The two chart gaps of a live black corner

The displayed incoming and outgoing ports are original track
occurrences at the literal retained midpoints. At these two
sites the old successor already makes the live corner turn.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData (HostDart)
open SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable (origin : Fin current.dartCount → Fin source.dartCount)

abbrev predecessor (valid : current.WellFormed) (d : Fin current.dartCount) :=
  (current.rotationPermutation valid * current.pairingPermutation valid).symm d
private abbrev R := source.checkerboardTrackRows well
private abbrev G := source.checkerboardTrackGraph well

/-- The reversed incoming port and outgoing port at each original
chart midpoint of the live corner at `d`. -/
def checkerboardLiveBlackCornerMidpointPorts (valid : current.WellFormed) (d : Fin current.dartCount) :
    Fin 2 → source.CheckerboardTrackDart × source.CheckerboardTrackDart :=
  ![(checkerboardTrackPrimalDart (origin d),checkerboardTrackDualDart (origin d)),
    (checkerboardTrackDualDart (origin (predecessor valid d)),
      checkerboardTrackPrimalDart (origin (current.pairing (predecessor valid d))))]

variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (history : List NumericCheckerboardEdit)

/-- These four spoke occurrences are retained in the actual live
carrier of the corner. -/
theorem checkerboardLiveBlackCornerMidpoint_kept (d : Fin current.dartCount)
    (black : colour.faceColour d = true) (i : Fin 2) :
    let pair := checkerboardLiveBlackCornerMidpointPorts origin valid d i
    let live := checkerboardLiveTrackGraph (well := well) origin colour history
    pair.1.1 ∈ live.edges ∧ pair.2.1 ∈ live.edges := by
  let before := predecessor valid d
  have previous : (current.rotationPermutation valid * current.pairingPermutation valid).SameCycle before d :=
    ⟨1,by rw [zpow_one]; exact (current.rotationPermutation valid * current.pairingPermutation valid).apply_symm_apply d⟩
  have beforeBlack : colour.faceColour before = true :=
    (colour.sameColour_of_sameFace previous).symm.trans black
  have blackSpoke (a : Fin current.dartCount) (black : colour.faceColour a = true) :
      (Sum.inr (origin a) : source.CheckerboardTrack) ∈
        (checkerboardLiveTrackGraph (well := well) origin colour history).edges := by
    have isHost : checkerboardHostDart colour a = a := by unfold checkerboardHostDart; rw [ite_eq_left black]
    have stays := (checkerboardLiveTrackGraph_chart (well := well) origin colour history a).2
    rwa [isHost] at stays
  fin_cases i
  · exact ⟨(checkerboardLiveTrackGraph_chart (well := well) origin colour history d).1,blackSpoke d black⟩
  · exact ⟨blackSpoke before beforeBlack,
      (checkerboardLiveTrackGraph_chart (well := well) origin colour history (current.pairing before)).1⟩

end SymPlGH.Source.MapCode
