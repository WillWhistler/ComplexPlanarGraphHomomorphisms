module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerAngles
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
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackConnected
/-!
# The actual frontier of a lifted black corner

The geometric face uses one of the two open sides of its exact
original rim. The whole frontier is that rim, with the same
curve occurrences in the measured drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn RadialPottsAssemblyGeometry Set

/-- Two disjoint open regions separated by a closed rim have that
whole rim as the frontier when it is approached
from the selected side. -/
theorem frontier_eq_of_openSides {rim U W : Set Plane}
    (uOpen : IsOpen U) (wOpen : IsOpen W) (apart : Disjoint U W)
    (covers : rimᶜ = U ∪ W) (approach : rim ⊆ closure U) : frontier U = rim := by
  rw [frontier,uOpen.interior_eq]
  have near : closure U ⊆ Wᶜ :=
    closure_minimal (fun _ inU inW => Set.disjoint_left.mp apart inU inW) wOpen.isClosed_compl
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨inClosure,outside⟩
    by_contra onSide
    have included : x ∈ U ∪ W := covers ▸ onSide
    exact near inClosure (included.resolve_left outside)
  · intro x onRim
    refine ⟨approach onRim,?_⟩
    intro inU
    have off : x ∈ rimᶜ := covers.symm ▸ Or.inl inU
    exact off onRim

end PlanarHom.MultiGraph.DirectedSimpleCycle

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Bridge.RotationWheel Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

end SymPlGH.Source.MapCode
