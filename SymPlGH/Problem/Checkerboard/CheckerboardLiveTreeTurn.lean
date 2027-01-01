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
public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap
public import SymPlGH.Source.Checkerboard.CheckerboardLiveContourPorts
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation

/-!
# The measured sectors along the live vertex and host trees

An original retained-row turn uses the physical half-edge or
face-side occurrences. Every other live incident arm lies on its
occupied angular side, with the same reflection as the midpoint
turns in the one original drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm Set

/-- Reading literal labels along a semiconjugacy preserves their
first-return segments in the image marking. -/
theorem FirstReturnSegment.map_embedding {A B : Type*} {p : Perm A} {q : Perm B}
    {kept : Set A} {start finish : A}
    (walk : FirstReturnSegment p kept start finish) (embed : A → B)
    (injective : Function.Injective embed) (commute : ∀ a, q (embed a) = embed (p a)) :
    FirstReturnSegment q (embed '' kept) (embed start) (embed finish) := by
  have powers (n : ℕ) : (q ^ n) (embed start) = embed ((p ^ n) start) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih,commute,pow_succ',Equiv.Perm.mul_apply]
  obtain ⟨length,positive,endAt,skip⟩ := walk
  refine ⟨length,positive,(powers length).trans (congrArg embed endAt),?_⟩
  intro k used early found
  obtain ⟨a,marked,equal⟩ := found
  exact skip k used early ((injective (equal.trans (powers k))) ▸ marked)

end SymPlGH.Source.Permutation

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData (HostDart)
open SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev R := source.checkerboardTrackRows well
private abbrev G := source.checkerboardTrackGraph well
private abbrev live := checkerboardLiveTrackGraph (well := well) origin colour state.2
private abbrev currentRotation := current.rotationPermutation valid
private abbrev currentFace := @currentRotation current valid * current.pairingPermutation valid
private abbrev originalRotation := source.rotationPermutation well
private abbrev originalFace := @originalRotation source well * source.pairingPermutation well

end SymPlGH.Source.MapCode
