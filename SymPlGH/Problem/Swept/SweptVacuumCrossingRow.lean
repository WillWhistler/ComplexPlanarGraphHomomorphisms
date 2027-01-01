module

public import SymPlGH.Problem.Swept.SweptOrderedCrossings

/-!
# The crossing row of a clean marked vacuum path

The times are read from the path itself. A single old occurrence
can appear more than once through its different contact addresses.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart

open Set unitInterval

variable {K : Type*} [Fintype K] {C : Plane ≃ₜ Plane} {old : K → Set Plane} {x z : Plane}
  (route : Path x z) (drawn : SweptSegmentChart C (fun _ : Unit => range route))
  (bank : SweptSegmentChart C old)

/-- The listed crossings between the drawn route and the bank. -/
abbrev RouteCrossing := {p : drawn.Address × bank.Address // p ∈ drawn.crossings bank}

/-- The exact times of the complete crossing row, ordered along
the actual oriented route. -/
structure VacuumRow where
  order : Fin (drawn.crossings bank).card ≃ drawn.RouteCrossing route bank
  time : Fin (drawn.crossings bank).card → I
  sorted : StrictMono time
  read : ∀ j, route (time j) = drawn.crossingPoint bank (order j).prop
  inside : ∀ j, Inside (time j)
  allContacts : ∀ (t : I) (i : K), route t ∈ old i ↔
    ∃ j, time j = t ∧ (order j).val.2.1 = i

/-- Enumerate labelled crossing occurrences without identifying
two contacts merely because they are on the same old trace. -/
def VacuumRow.addresses (row : VacuumRow route drawn bank) : List (drawn.RouteCrossing route bank) :=
  List.ofFn row.order

end PlanarHom.MultiGraph.SweptSegmentChart
