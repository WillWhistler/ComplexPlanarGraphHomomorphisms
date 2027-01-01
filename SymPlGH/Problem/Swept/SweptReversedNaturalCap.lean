module

public import SymPlGH.Problem.Swept.SweptCapPrintedDirection
public import SymPlGH.Problem.Swept.SweptNumberedNaturalBody
public import SymPlGH.Problem.ReversedRibbonBranch
public import SymPlGH.Problem.NaturalRibbonBody
public import SymPlGH.Core.Native.NativeOwnerCouponCompletion
/-!
# Interpret the genuinely reversed old cap

The reflected tree is sewn from its actual opposite child arcs.
The incoming duality of its same first mark returns it to the
same shared gap. The reflected cap then uses its own evaluations.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.NaturalSweptRegionBody

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn BodyContour SymPlGH SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  {root : V ⊕ E} {P : D.SweptRegionCapPlacement W root}
  {pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s))}
  {coupons : NaturalRibbonCoupons P.plates P.bands (D.sweptRegionComponent W root).vertices kind pass}
  (body : NaturalSweptRegionBody pairings P coupons)

local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort W
local notation "original" => D.sweptCapOriginalDart W
local notation "capKind" => kind ∘ original
local notation "capPass" => fun a => pass (original a)

include body

end PlanarHom.MultiGraph.PlaneDrawing.NaturalSweptRegionBody
