module

public import SymPlGH.Problem.Swept.SweptOrderedCrossings
public import SymPlGH.Problem.Ordered.OrderedCutIncidences
public import SymPlGH.Problem.Ordered.OrderedEdgeCuts
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
/-!
# Subdivide original old ribbons at their emitted sweep contacts

A contact comes from the common measured segment chart. Its name
contains the original old ribbon and the actual rim or chord segment.
The subdiagram retains precisely the contacts on the selected cell.
Existing vertices retain their original names and are never split again.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart

open Set unitInterval
open scoped BigOperators

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  (old : SweptSegmentChart chart (fun e : E => range (D.curve e)))
  (gates : SweptSegmentChart chart boundary)

/-- The emitted coupon address is the actual pair of original
segments. Both original names survive in this address. -/
abbrev EmittedSweepContact := {a : old.Address × gates.Address // a ∈ old.crossings gates}

/-- The point of an emitted sweep contact. -/
def emittedSweepPoint (a : old.EmittedSweepContact gates) : Plane :=
  old.crossingPoint gates a.prop

/-- A new cut uses a selected emitted contact away from the
vertices that already occur in the original drawing. -/
abbrev SweepContactOn (sites : Set Plane) :=
  {a : old.EmittedSweepContact gates // old.emittedSweepPoint gates a ∈ sites \ range D.point}

/-- Emitted contacts on the boundary of the selected old cell. -/
abbrev CellSweepContact (W : Plane ≃ₜ Plane) :=
  old.SweepContactOn gates (frontier (homeomorphicClosedDisk W))

end PlanarHom.MultiGraph.SweptSegmentChart
