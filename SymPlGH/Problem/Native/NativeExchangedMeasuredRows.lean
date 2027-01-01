module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeRailExchange

/-!
# The old rail graph with its coherent exchanged rotation

The doubled-spoke exchange acts on both ends of each rail.
It preserves every original vertex and the plane Euler measure,
so the same named graph has the exchanged cyclic row at each site.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted PlanarHom.PlanarityLRRealization
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.Fisher
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

abbrev graph_nativeExchangedMeasuredRows := checkerboardNativeRailSkeleton input success seed
abbrev NativeExchangedMeasuredRows.wires := CheckerboardNativeWire input success
open NativeExchangedMeasuredRows
private abbrev flip := checkerboardNativeDartRailExchange input success
private abbrev ordinary := checkerboardNativeRotationRows input success seed
abbrev NativeExchangedMeasuredRows.exchanged := checkerboardNativeExchangedRotation input success seed

private theorem flip_intertwines (d : Dart (wires input success)) :
    flip input success (exchanged input success seed d) =
      (ordinary input success seed).rotation (flip input success d) :=
  checkerboardNativeDartRailExchange_twice input success _

theorem exchanged_sameCycle (a b : Dart (wires input success)) :
    (exchanged input success seed).SameCycle a b ↔
      ((graph_nativeExchangedMeasuredRows input success seed).dartPair a).1 = ((graph_nativeExchangedMeasuredRows input success seed).dartPair b).1 := by
  rw [sameCycle_congr (flip input success) (flip_intertwines input success seed),
    checkerboardNativeRotationRows_rotation,checkerboardNativeDirectedRotation_sameCycle,
    checkerboardNativeDartRailExchange_host,checkerboardNativeDartRailExchange_host]

/-- The physical exchanged rotation on the same named rail graph. -/
def checkerboardNativeExchangedRotationRows : RotationRows (graph_nativeExchangedMeasuredRows input success seed) :=
  RotationRows.ofHostOrbits (graph_nativeExchangedMeasuredRows input success seed) (exchanged input success seed)
    (exchanged_sameCycle input success seed)

end SymPlGH.Record
