module

public import SymPlGH.Problem.Swept.SweptRouteContactCuts
public import SymPlGH.Problem.Swept.SweptVacuumCrossingRow
public import SymPlGH.Problem.Swept.SweptGateExteriorCorridor
public import SymPlGH.Source.Numeric.NumericSweptVacuumGateExit

/-!
# The paid exit row at an actual opposite-shore gate

The occurrence row is read in the orientation of the vacuum.
Each internal event uses the new cut of its original old edge.
The last event is the first contact with the physical rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Polygonal
open SymPlGH.Source

namespace SweptSegmentChart

variable {X E K : Type} {G : MultiGraph X E} {D : PlaneDrawing G}
  [Fintype E] [Fintype K] {C : Plane ≃ₜ Plane} {paths : K → Set Plane}
  (routes : SweptSegmentChart C paths)
  (bank : SweptSegmentChart C (fun e : E => range (D.curve e)))

private def pathChart (k : K) {x y : Plane} (p : Path x y) (read : paths k = range p) :
    SweptSegmentChart C (fun _ : Unit => range p) where
  count := fun _ => routes.count k
  piece := fun _ => routes.piece k
  read := fun _ => read.symm.trans (routes.read k)

/-- The measured events of one protected route, attached to the
same numbered cuts as the entire pair of routes. -/
structure PaidGateRoute {H : Plane ≃ₜ Plane} {shore : Bool → Set Plane} (own : Bool)
    (gate : SweptPhysicalGate H H (shore (!own))) {x : Plane} (path : Path x gate.point)
    (site : K) (P : routes.RouteContactCuts bank) where
  count : ℕ
  time : Fin count → I
  strict : StrictMono time
  beforeEnd : ∀ i, Inside (time i)
  cut : Fin count ↪ P.cuts.Cut
  nameAtSite : ∀ i, (P.names (cut i)).val.1.1 = site
  pointAtCut : ∀ i, path (time i) = (P.cuts.drawing D).point (.inr (cut i))
  allOldContacts : ∀ (t : I) (e : E), path t ∈ range (D.curve e) ↔
    ∃ i, time i = t ∧ (cut i).1 = e
  allAtSite : ∀ e : routes.CrossingAddress bank, e.val.1.1 = site →
    ∃ i, P.names (cut i) = e

namespace PaidGateRoute

variable {routes bank} {H : Plane ≃ₜ Plane} {shore : Bool → Set Plane} {own : Bool}
  {gate : SweptPhysicalGate H H (shore (!own))} {x : Plane} {path : Path x gate.point}
  {site : K} {P : routes.RouteContactCuts bank}
  (R : routes.PaidGateRoute bank own gate path site P)

/-- Give the vacuum-entry rail of each new coupon its fresh
address above the supplied original coupon bound. -/
def addresses (base : ℕ) : List SweptWireAddress :=
  List.ofFn (fun i : Fin R.count => (base + ((Fintype.equivFin P.cuts.Cut) (R.cut i)).val,0))

/-- A gate route has one address per step. -/
theorem addresses_length (base : ℕ) : (R.addresses base).length = R.count := List.length_ofFn

/-- The same chronological row for the evaluation of the local transports. -/
def roster : List (routes.CrossingAddress bank) := List.ofFn (fun i => P.names (R.cut i))

/-- The number of gates on a paid route is at most the number of crossings. -/
theorem count_le : R.count ≤ (routes.crossings bank).card := by
  have count := Fintype.card_le_of_injective R.cut R.cut.injective
  rw [Fintype.card_fin,Fintype.card_congr P.names,Fintype.card_coe] at count
  exact count

end PaidGateRoute
end SweptSegmentChart
end PlanarHom.MultiGraph
