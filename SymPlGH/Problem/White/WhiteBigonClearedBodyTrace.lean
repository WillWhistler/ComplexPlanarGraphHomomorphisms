module

public import SymPlGH.Problem.Swept.SweptNumberedNaturalBody
public import SymPlGH.Problem.White.WhiteBigonMeasuredCapTrace
public import SymPlGH.Problem.White.WhiteBigonOriginalHostClockProgram

/-!
# The cleared old body at the actual white-bigon host step

The typed tensor follows the selected original wires through the
numbered caps. Opening its two measured exterior blocks gives
the old map in the exact merged host trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open CategoryTheory MonoidalCategory ExactPairing
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn BodyContour
open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.PhysicalPassage
open CopyPartition SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort H)] {root : V ⊕ E}
  {cap : D.SweptRegionCapPlacement H root}
  {host : Bool → MarkedOwnerCut.Category R embed}
  {kind : Dart (E × Bool) → MarkedOwnerCut.Category R embed} {pass : ∀ a, Passages host (kind a)}
  {pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s))}
  {coupons : NaturalRibbonCoupons cap.plates cap.bands (D.sweptRegionComponent H root).vertices kind pass}
  (body : NaturalSweptRegionBody pairings cap coupons)

local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort H
local notation "capKind" => kind ∘ D.sweptCapOriginalDart H
local notation "capPass" => fun a => pass (D.sweptCapOriginalDart H a)

variable {W : MarkedOwnerCut.Category R embed} (incoming : Passages host W)
  {right leftDual : List (Dart (E × Bool) ⊕ D.SweptCutPort H)}
  (sides : cap.contour.exteriorPorts = right ++ leftDual)
  [ExactPairing W (tensorWord (kind ∘ D.sweptCapOriginalDart H) leftDual)]
  (J : Chart R embed W) (K : Chart R embed (tensorWord (kind ∘ D.sweptCapOriginalDart H) right))
  (L : Chart R embed (host false)) {colour : L.Index ↪ (Fin l ⊕ Fin r)}
  {u v : ℕ} {inSide : Fin u → Bool} {outSide : Fin v → Bool}

local notation "M" => Matrix L.Index L.Index ℂ

end SymPlGH.TwoSorted
