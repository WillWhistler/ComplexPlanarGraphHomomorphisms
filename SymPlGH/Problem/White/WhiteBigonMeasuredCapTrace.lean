module

public import SymPlGH.Problem.White.WhiteBigonOpenCapCoupon
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonOpenTrace
public import SymPlGH.Problem.Swept.SweptRegionCapPlacement

/-!
# Read the cleared measured cap at its two original host intervals

The cut body supplies the natural open coupon. Its target and
input-dual words are the consecutive blocks of the actual cap.
The two host products retain their indexed original intervals.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

open CategoryTheory MonoidalCategory ExactPairing
open Kasteleyn BodyContour SymPlGH.PhysicalPassage

variable {V E C : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort H)] {root : V ⊕ E}
  [Category* C] [MonoidalCategory C] {host : Bool → C} {W : C}
  (cap : D.SweptRegionCapPlacement H root)

local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort H

end PlanarHom.MultiGraph.PlaneDrawing.SweptRegionCapPlacement

namespace SymPlGH.TwoSorted

open CategoryTheory MonoidalCategory ExactPairing
open PlanarHom MultiGraph Kasteleyn BodyContour
open SymPlGH Source CopyPartition PhysicalPassage SymPlGH.TwoSorted.MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
local notation "C" => MarkedOwnerCut.Category R embed

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort H)] {root : V ⊕ E}
  (cap : D.SweptRegionCapPlacement H root)

variable {W : MarkedOwnerCut.Category R embed} {host : Bool → MarkedOwnerCut.Category R embed}
  (kind : (Dart (E × Bool) ⊕ D.SweptCutPort H) → MarkedOwnerCut.Category R embed)
  (pass : ∀ a, Passages host (kind a))
  (incoming : Passages host W) {right leftDual : List (Dart (E × Bool) ⊕ D.SweptCutPort H)}
  (sides : cap.contour.exteriorPorts = right ++ leftDual)
  [ExactPairing W (tensorWord kind leftDual)]
  (J : Chart R embed W) (K : Chart R embed (tensorWord kind right)) (L : Chart R embed (host false))
  {colour : L.Index ↪ (Fin l ⊕ Fin r)} {u v : ℕ} {inSide : Fin u → Bool} {outSide : Fin v → Bool}

local notation "M" => Matrix L.Index L.Index ℂ

end SymPlGH.TwoSorted
