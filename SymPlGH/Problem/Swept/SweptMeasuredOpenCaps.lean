module

public import SymPlGH.Problem.Swept.SweptComponentRimOrientation
public import SymPlGH.Problem.Swept.SweptCapEitherDirection
public import SymPlGH.Problem.Swept.SweptNaturalComponentRim
public import SymPlGH.Problem.Swept.SweptMidpointReversal
public import SymPlGH.Problem.Swept.SweptAssembledNativeCaps

/-!
# Build the typed connected caps in the measured shared order

The connected cap starts at the actual first retained port.
If the shared traversal reads its other direction, the same
original tree is read using the measured reversed coupon states.
The paid closure leaves precisely the shared component subword.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn BodyContour SymPlGH SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  [DecidableEq (D.SweptRegionLabel W)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (rim : D.SweptSharedComponentRim W clear row)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  (pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))

local notation "Cut" => D.SweptCutPort W
local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort W
local notation "capKind" => kind ∘ D.sweptCapOriginalDart W
local notation "capPass" => fun a => pass (D.sweptCapOriginalDart W a)
local notation "augmented" => D.sweptWindowAugmentedDrawing W clear row
local notation "component" => D.sweptCutComponent W

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
