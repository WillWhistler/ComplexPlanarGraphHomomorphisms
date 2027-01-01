module

public import SymPlGH.Source.NativeCurrentItinerary
public import SymPlGH.Problem.NamedCurrentWireTrace
public import SymPlGH.Problem.Measured.MeasuredSweptWireRetraction

/-!
# The actual old rail pieces from a vacuum to its owner

Every drawn piece uses the outgoing rail and its paired input
in the original wire table. Local port labels distinguish
repeated visits to a transport centre.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.NativeCurrentIncidences

open PlanarHom.MultiGraph unitInterval Set

variable {T V O : Type*} {width : T → ℕ} {incidence : NativeCurrentIncidences width V O}

/-- Identify the port at which an original wire piece starts. -/
def outgoingSource : (CurrentCouponRail width ⊕ V) → incidence.Port
  | .inl rail => .inr (.inl rail)
  | .inr vacuum => .inl vacuum

private theorem stepPort (incidence : NativeCurrentIncidences width V O) {a b : incidence.Port}
    (step : incidence.next a = some b) :
    ∃ out : CurrentCouponRail width ⊕ V,
      outgoingSource (incidence := incidence) out = a ∧ Sum.inr (incidence.wire out) = b := by
  rcases a with v | a
  · exact ⟨.inr v,rfl,Option.some.inj step⟩
  · rcases a with rail | owner
    · exact ⟨.inl rail,rfl,Option.some.inj step⟩
    · cases step

/-- The original macro graph with the real curves at its joined
ports. Slots of one coupon may use the same point. -/
structure Drawn (incidence : NativeCurrentIncidences width V O) where
  point : incidence.Port → Plane
  piece : ∀ out : CurrentCouponRail width ⊕ V,
    Path (point (outgoingSource (incidence := incidence) out)) (point (.inr (incidence.wire out)))
  address : CurrentCouponRail width ↪ SweptWireAddress
  addressPoint : SweptWireAddress → Plane
  readAddress : ∀ rail, addressPoint (address rail) = point (.inr (.inl rail))

namespace Drawn

variable (D : incidence.Drawn)

variable {v : V} {n : ℕ} (route : incidence.Itinerary v (n+1))

/-- Extend the finite ordered point roster with its owner for
indices outside its range. All accessed indices are in range. -/
def routePoint (k : ℕ) : Plane :=
  if h : k < n+2 then D.point (route.visited ⟨k,h⟩) else D.point (.inr (.inr route.owner))

/-- The route point at a port index is the drawn point of the vertex visited there. -/
@[simp]
theorem routePoint_port (k : Fin (n+2)) : D.routePoint route k.val = D.point (route.visited k) := by
  simp only [routePoint,k.isLt,dite_true,Fin.eta]

end Drawn
end SymPlGH.Source.NativeCurrentIncidences
