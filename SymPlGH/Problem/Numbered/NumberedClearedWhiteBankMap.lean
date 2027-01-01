module

public import SymPlGH.Problem.White.WhiteBigonClearedBodyTrace

/-!
# Open the numbered cleared body on both original banks

The cap reader closes exactly the original residual pairs.
Opening the genuine incoming dual word returns one morphism
natural for both shores on those same printed boundary blocks.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.NaturalSweptRegionBody

open CategoryTheory MonoidalCategory ExactPairing
open PlanarHom MultiGraph PlaneDrawing Kasteleyn BodyContour
open SymPlGH SymPlGH.PhysicalPassage

/-- The exact map of the capped old drawing is the two-bank
coupling, with the same numbered residual instructions and
the genuine ordered incoming evaluation. -/
theorem exists_numberedClearedBankMap
    {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
    [DecidableEq E] [DecidableEq (D.SweptCutPort H)] {root : V ⊕ E}
    {cap : D.SweptRegionCapPlacement H root}
    {C : Type} [Category* C] [MonoidalCategory C] {host : Bool → C}
    {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
    {pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s))}
    {coupons : NaturalRibbonCoupons cap.plates cap.bands (D.sweptRegionComponent H root).vertices kind pass}
    (body : NaturalSweptRegionBody pairings cap coupons)
    {W : C} (incoming : Passages host W)
    {right leftDual : List (Dart (E × Bool) ⊕ D.SweptCutPort H)} (sides : cap.contour.exteriorPorts = right ++ leftDual)
    [ExactPairing W (tensorWord (kind ∘ D.sweptCapOriginalDart H) leftDual)]
    (edgeNumber : E × Bool ↪ ℕ) (portNumber : (Dart (E × Bool) ⊕ D.SweptCutPort H) ↪ ℕ)
        (reads : cap.ReadsPaidCaps edgeNumber portNumber)
    (caps : ∀ e s, letI := pairings e s
      Natural (pair (pass (e,s)) (pass (e,!s))) (unit host) (ε_ (kind (e,!s)) (kind (e,s))))
    (evaluation : Natural (pair (wordPassages (kind ∘ D.sweptCapOriginalDart H)
        (fun a => pass (D.sweptCapOriginalDart H a)) leftDual) incoming)
      (unit host) (ε_ W (tensorWord (kind ∘ D.sweptCapOriginalDart H) leftDual))) :
    let printed := numberedBodyResidualRoster (cap.contour.remaining.toList.map edgeNumber,
        cap.contour.ports.map portNumber)
    ∃ close : tensorWord (kind ∘ D.sweptCapOriginalDart H) cap.contour.ports ⟶ tensorWord
        (kind ∘ D.sweptCapOriginalDart H) cap.contour.exteriorPorts,
      let old : W ⟶ tensorWord (kind ∘ D.sweptCapOriginalDart H) right :=
        openWhiteBigonCap (W := W) cap.contour (kind ∘ D.sweptCapOriginalDart H) (right := right)
            (leftDual := leftDual) sides (body.uncapped ≫ close)
      NumberedNaturalCap (kind ∘ D.sweptCapOriginalDart H) pairings cap.contour printed.2 close ∧
      printed.1 = (right.map portNumber ++ leftDual.map portNumber) ∧
      printed.2.length = cap.contour.remaining.card ∧
      Natural incoming (wordPassages (kind ∘ D.sweptCapOriginalDart H) (fun a => pass (D.sweptCapOriginalDart H a))
          right) old := by
  dsimp only
  obtain ⟨close,outside,count,action,natural⟩ := body.exists_numberedCleared edgeNumber portNumber reads caps
  refine ⟨close, action, ?_, count, openWhiteBigonCap_natural cap.contour (kind ∘ D.sweptCapOriginalDart H)
      (right := right) (leftDual := leftDual) sides (fun a => pass (D.sweptCapOriginalDart H a)) incoming _ natural
      evaluation⟩
  exact outside.trans (by rw [sides,List.map_append])

end PlanarHom.MultiGraph.PlaneDrawing.NaturalSweptRegionBody
