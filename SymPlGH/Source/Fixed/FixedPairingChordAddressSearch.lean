module

public import SymPlGH.Source.Fixed.FixedPairingChordAddress
public import SymPlGH.Source.OrderedChordRegionSelection
public import SymPlGH.Source.Fixed.FixedPairingCurveComponents
public import SymPlGH.Diagram.CodeClosedPairingDartEquiv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import SymPlGH.Source.CyclicPortShift
public import SymPlGH.Source.Fixed.FixedPairingChordSwitchCriterion
/-!
# Bounded search for an addressed chord switch

At each displayed vertex and cyclic cut, enumerate the first
endpoints of two chords. Their other endpoints are read from the
mate table. This search tests the three conditions for a decreasing
switch directly on the numbered shape.
-/

@[expose] public section

namespace SymPlGH.Source.FixedPortPairing

open SymPlGH.Diagram

variable {code : ShapeCode} (pairing : FixedPortPairing code)

/-- A switch ready to execute, with the old first chord closed and
the second chord on a different curve. -/
abbrev LegalChordSwitch := {address : ChordSwitchAddress code //
  address.Fits pairing ∧ address.Unseparated pairing ∧ address.FirstClosed pairing ∧ address.DistinctCurves pairing}

variable (well : code.WellFormed)

end SymPlGH.Source.FixedPortPairing
