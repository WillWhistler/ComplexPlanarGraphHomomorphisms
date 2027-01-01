module

public import SymPlGH.Problem.White.WhiteBigonParallelTrace
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonOpenTrace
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
public import Mathlib.Order.Fin.Basic
public import SymPlGH.Problem.White.WhiteBigonStraddlingWord

/-!
# Read the parallel host trace at its original numbered slots

The common crossing index reads the two physical rows in
opposite directions. The old intervals between crossings
are taken from the same measured cuts on the original rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH Source CopyPartition
open PlanarHom.MultiGraph Set unitInterval

variable {n m : ℕ} {S : PermutationSystem (Fin n)} (cut : S.faceDual.DegreeTwoCut) (left : Bool)
  {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [StarRing K]

local notation "M" => Matrix ι ι K

variable {A B : Type} {L R : Plane ≃ₜ Plane} {leftPoint : A → Plane} {rightPoint : B → Plane}
  (oldLeft : RoundRimRow L leftPoint) (oldRight : RoundRimRow R rightPoint)
  (leftFlag : A → Fin n) (rightFlag : B → Fin n)

end SymPlGH.TwoSorted
