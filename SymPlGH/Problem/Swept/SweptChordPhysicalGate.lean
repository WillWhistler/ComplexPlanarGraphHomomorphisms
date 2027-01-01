module

public import SymPlGH.Problem.Swept.SweptChordCells
public import SymPlGH.Problem.Measured.MeasuredJordanArcPath

/-!
# A physical boundary window for every swept chord cell

A maximal cut supplies a physical rim interval on its retained side.
A disk with an empty chord roster uses the given physical interval
on its boundary.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- A physical gate of a swept chord cell: a boundary point with an open window around it meeting
    the physical set only as prescribed. -/
structure SweptPhysicalGate (H C : Plane ≃ₜ Plane) (physical : Set Plane) where
  point : Plane
  window : Set Plane
  openWindow : IsOpen window
  near : point ∈ window
  onRim : point ∈ frontier (homeomorphicClosedDisk H)
  sameRim : frontier (homeomorphicClosedDisk C) ∩ window =
    frontier (homeomorphicClosedDisk H) ∩ window
  physicalRim : frontier (homeomorphicClosedDisk H) ∩ window ⊆ physical

end PlanarHom.MultiGraph
