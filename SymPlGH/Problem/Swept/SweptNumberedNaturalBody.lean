module

public import SymPlGH.Problem.Swept.SweptNaturalCap
public import SymPlGH.Problem.Swept.SweptPaidCapContour
public import SymPlGH.Problem.Numbered.NumberedNaturalCap

/-!
# Clear the actual swept body on its numbered cap instructions

The numerical cap program and the interpreted tensor use the
same mate occurrences and leave the same exterior port word.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.PlaneDrawing.NaturalSweptRegionBody

open CategoryTheory MonoidalCategory ExactPairing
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
local notation "capKind" => kind ∘ D.sweptCapOriginalDart W
local notation "capPass" => fun a => pass (D.sweptCapOriginalDart W a)

/-- The exact paid roster yields a natural old tensor. Every
step uses the typed pair at its printed deletion offset. -/
theorem exists_numberedCleared
    (edgeNumber : E × Bool ↪ ℕ) (portNumber : Port ↪ ℕ) (reads : P.ReadsPaidCaps edgeNumber portNumber)
    (evaluation : ∀ e s, letI := pairings e s
      Natural (pair (pass (e,s)) (pass (e,!s))) (unit host) (ε_ (kind (e,!s)) (kind (e,s)))) :
    let printed := numberedBodyResidualRoster (P.contour.remaining.toList.map edgeNumber,P.contour.ports.map portNumber)
    ∃ close : tensorWord capKind P.contour.ports ⟶ tensorWord capKind P.contour.exteriorPorts,
      printed.1 = P.contour.exteriorPorts.map portNumber ∧
      printed.2.length = P.contour.remaining.card ∧
      NumberedNaturalCap capKind pairings P.contour printed.2 close ∧
      Natural (unit host) (wordPassages capKind capPass P.contour.exteriorPorts) (body.uncapped ≫ close) := by
  obtain ⟨outside,trace,count⟩ := reads
  obtain ⟨close,action⟩ := trace.exists_numberedNaturalCap capKind pairings
  exact ⟨close,outside,count,action,natural_comp (body.uncapped_natural evaluation) (action.natural capPass evaluation)⟩

end PlanarHom.MultiGraph.PlaneDrawing.NaturalSweptRegionBody

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set Kasteleyn PlaneDrawing BodyContour
open CategoryTheory MonoidalCategory ExactPairing
open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.PhysicalPassage

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)
  [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]

local notation "cutDrawing" => M.cuts.drawing D

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (M.cuts.Piece × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  {root : (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece}
  {P : (M.cuts.drawing D).SweptRegionCapPlacement W root}
  {pairings : ∀ e : M.cuts.Piece × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s))}
  {coupons : NaturalRibbonCoupons P.plates P.bands ((M.cuts.drawing D).sweptRegionComponent W root).vertices kind pass}
  (body : NaturalSweptRegionBody pairings P coupons)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
