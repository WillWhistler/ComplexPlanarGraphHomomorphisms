module

public import SymPlGH.Problem.Swept.SweptCellBodyComponent
public import SymPlGH.Problem.DrawnCurrentIncidences

/-!
# Locate a current rail cut in the original old body

The same old edge occurrence is read as a curve in the local body
and as a piece of the actual vacuum itinerary. Endpoint sites are
shared when two rails meet the same transport coupon.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.NativeCurrentIncidences.Drawn

open Set unitInterval PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlaneDrawing

variable {T V O : Type*} {X E : Type} {width : T → ℕ} {incidence : NativeCurrentIncidences width V O}
  {G : PlanarHom.MultiGraph X E} {D : PlaneDrawing G} (old : incidence.Drawn)

/-- Match the current's actual outgoing wire table with the
corresponding old-only pieces of the original drawing. Neither
rail renaming nor a shared coupon centre changes an edge name. -/
structure BodyPlacement (D : PlaneDrawing G) where
  site : incidence.Port → X
  edge : (CurrentCouponRail width ⊕ V) ↪ E
  src : ∀ out, G.src (edge out) = site (outgoingSource (incidence := incidence) out)
  dst : ∀ out, G.dst (edge out) = site (.inr (incidence.wire out))
  point_read : ∀ p, D.point (site p) = old.point p
  edge_read : ∀ out t, D.curve (edge out) t = old.piece out t

variable {old} (place : old.BodyPlacement D) (C : Plane ≃ₜ Plane)

end SymPlGH.Source.NativeCurrentIncidences.Drawn
