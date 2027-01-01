module

public import SymPlGH.Problem.Swept.SweptForwardCouponReferences
public import SymPlGH.Problem.Swept.SweptBodyFromCouponTable

/-!
# Sew the exact forward ribbon into one original body cap

The forward collar's original rotation rows select the coupon
table at the chosen start and every actual graft. The cap and
sewn body are built on those same physical plates and strips.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.NumberedRibbonCouponTable

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn PlanarityLRRealization BodyContour SymPlGH.PhysicalPassage
open SymPlGH.Bridge.RotationWheel

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  {rotation : RotationRows G.subdivide} (table : NumberedRibbonCouponTable rotation kind pass)
  (pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))

local notation "Site" => V ⊕ E
local notation "Edge" => E × Bool

variable {U : (V ⊕ E) → Set Plane} {T : (E × Bool) → Set Plane}
  (plates : ∀ v, ExactDrawingVertexDisk D.subdivide v (U v))
  (bands : ∀ e, ExactDrawingEdgeStrip plates e (T e))

end PlanarHom.MultiGraph.PlaneDrawing.NumberedRibbonCouponTable
