module

public import SymPlGH.Problem.Measured.MeasuredRibbonCouponTable
public import SymPlGH.Problem.Swept.SweptNaturalComponentRim
/-!
# Sew the swept cap from the original coupon table

The old table is indexed by the original directed rotation. The
placed cap supplies the exact strip support used to read its
chosen root and every actual incoming mate.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.NumberedRibbonCouponTable

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn PlanarityLRRealization BodyContour SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  [DecidableEq (D.SweptRegionLabel W)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (rim : D.SweptSharedComponentRim W clear row)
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
