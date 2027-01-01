module

public import SymPlGH.Problem.NamedSweptGateExit

/-!
# Read the transverse direction at a measured ribbon gate

The two local sides refer to the original paid word's input
and output. The approaching current occupies one side and
its departing leg occupies the other close to the mark.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptGateCrossing

open Set unitInterval

variable {H C : Plane ≃ₜ Plane} {physical points : Set Plane} {x : Plane}
  {gate : SweptPhysicalGate H C physical} (route : SweptGateCrossing gate points x)

/-- Side `false` is the input of the original forward paid
map, and side `true` its output, in the placed local chart.
The two strict time intervals read the same transverse gate. -/
structure ReadsRibbonDirection (sides : Bool → Set Plane) (backwards : Bool) : Prop where
  apart : Disjoint (sides false) (sides true)
  approachSide : ∃ a : I, a < 1 ∧ ∀ t : I, a < t → t < 1 →
    route.approach t ∈ gate.window ∩ sides backwards
  departureSide : ∃ b : I, 0 < b ∧ ∀ t : I, 0 < t → t < b →
    route.departure t ∈ gate.window ∩ sides (!backwards)

end PlanarHom.MultiGraph.SweptGateCrossing
