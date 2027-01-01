module

public import SymPlGH.Problem.Swept.SweptForwardCouponBody
public import SymPlGH.Problem.Swept.SweptMeasuredOpenCaps
public import SymPlGH.Problem.Numbered.NumberedClosedBodyCapPlacement

/-!
# Close the paid forward coupon states on the actual measured rim

The numbered caps use the sewn body on the selected forward
ribbon. Open components keep the exact order of their measured
leads and closed components contribute a scalar at the unit.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn BodyContour SymPlGH SymPlGH.PhysicalPassage PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  [DecidableEq (D.SweptRegionLabel W)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (rim : D.SweptSharedComponentRim W clear row)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  (pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))
  {rotation : RotationRows G.subdivide} (table : NumberedRibbonCouponTable rotation kind pass)

local notation "Cut" => D.SweptCutPort W
local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort W
local notation "augmented" => D.sweptWindowAugmentedDrawing W clear row
local notation "component" => D.sweptCutComponent W

section

variable (ribbon : D.HasSweptForwardCouponRibbon W rotation)
include table ribbon

end

variable
  (original : MeasuredPlaneDrawing rotation) (sameDrawing : original.drawing = D.subdivide)
  (forward : ∀ v, (original.row v).Forward)

include table original sameDrawing forward

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
