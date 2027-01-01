module

public import SymPlGH.Problem.Swept.SweptChordPhysicalGate
public import SymPlGH.Problem.RoundDiskChord
public import PlanarHom.CirclePoleChart
public import SymPlGH.Problem.Swept.SweptGateExteriorCorridor
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.Swept.SweptCrossingRoster
public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.RoundLegCrossing
public import SymPlGH.Problem.Swept.SweptProperArcPhysicalGate
public import SymPlGH.Problem.ProperDiskArcIsotopy
public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import SymPlGH.Problem.RelativeEvacuationLegs
public import SymPlGH.Problem.Measured.MeasuredEndSeamComplement
public import PlanarHom.RadialPottsAssemblyRibbonMiddle
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.RoundRimArcCoordinates
public import SymPlGH.Problem.RoundRimRecut
public import SymPlGH.Problem.RoundRimRows
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import Mathlib.Data.List.FinRange
public import PlanarHom.RoutingMachinePrimitives
public import PlanarHom.ListDropMachines
public import PlanarHom.ListFlattenMachines

/-!
# Compile a cut through the original rim slot row

Each slot carries its written payload. The cut visits the same slots
after the numerical gap, in the selected direction, and concatenates
their rows without changing the payloads.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

private abbrev N := BitEncoding.nat
private abbrev Cut := N.prod BitEncoding.bool

/-- Read the stored rim slots after the given gap. -/
def numberedRimPortRoster {A : Type} (input : (ℕ × Bool) × List (List A)) : List A :=
  let row := input.2.drop input.1.1 ++ input.2.take input.1.1
  (if input.1.2 then row.reverse else row).flatten

end SymPlGH
