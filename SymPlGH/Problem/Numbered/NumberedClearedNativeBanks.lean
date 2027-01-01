module

public import SymPlGH.Problem.Numbered.NumberedClearedWhiteBankMap
public import SymPlGH.Problem.Native.NativeOccupiedTwoBankNaturality

/-!
# Read the actual capped old drawing on its occupied native banks

The numbered cap gives the same old map used by the cleared
white-bigon computation. Its two naturality equations give the
forward intertwiners of the original paid bank words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open CategoryTheory MonoidalCategory ExactPairing
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn BodyContour
open SymPlGH SymPlGH.PhysicalPassage
open scoped Kronecker

set_option maxRecDepth 2048 in
/-- The printed residual caps and occupied native bank labels
provide both forward equations for this exact cleared old map.
The right-word comparison may rebracket the same original ports. -/
theorem exists_numberedClearedNativeBankMap
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
    {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {lc rc : I ↪ Fin l ⊕ Fin r} {S : Type} {one : S} {sources : S → PlacedCheckerboardSource R false true lc rc embed}
    (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
    {U V : MixedMatrixWord} (u : MarkedOwnerCut U) (v : MarkedOwnerCut V)
    {p : Fin u.length → R.PortCurrent} {q : Fin v.length → R.PortCurrent}
    (before : NativeMarkedSourcePacket sources one one u.shores p X)
    (after : NativeMarkedSourcePacket sources one one v.shores q Y)
    {Vertex Edge : Type} {G : MultiGraph Vertex Edge} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
    [DecidableEq Edge] [DecidableEq (D.SweptCutPort H)] {root : Vertex ⊕ Edge}
    {cap : D.SweptRegionCapPlacement H root}
    {kind : Dart (Edge × Bool) → NativeOccupiedCut.Category R embed}
    {pass : ∀ d, Passages (checkerboardHosts L Q) (kind d)}
    {pairings : ∀ e : Edge × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s))}
    {coupons : NaturalRibbonCoupons cap.plates cap.bands (D.sweptRegionComponent H root).vertices kind pass}
    (body : NaturalSweptRegionBody pairings cap coupons)
    {right leftDual : List (Dart (Edge × Bool) ⊕ D.SweptCutPort H)}
    (sides : cap.contour.exteriorPorts = right ++ leftDual)
    [ExactPairing (chartOf u before.cut).1 (tensorWord (kind ∘ D.sweptCapOriginalDart H) leftDual)]
    (edgeNumber : Edge × Bool ↪ ℕ) (portNumber : (Dart (Edge × Bool) ⊕ D.SweptCutPort H) ↪ ℕ)
    (reads : cap.ReadsPaidCaps edgeNumber portNumber)
    (caps : ∀ e s, letI := pairings e s
      Natural (pair (pass (e,s)) (pass (e,!s))) (unit (checkerboardHosts L Q)) (ε_ (kind (e,!s)) (kind (e,s))))
    (evaluation : Natural (pair (wordPassages (kind ∘ D.sweptCapOriginalDart H)
        (fun d => pass (D.sweptCapOriginalDart H d)) leftDual)
        (bankPassages L Q u before)) (unit (checkerboardHosts L Q))
      (ε_ (chartOf u before.cut).1 (tensorWord (kind ∘ D.sweptCapOriginalDart H) leftDual)))
    (rebracket : tensorWord (kind ∘ D.sweptCapOriginalDart H) right ≅ (chartOf v after.cut).1)
    (together : Natural (wordPassages (kind ∘ D.sweptCapOriginalDart H) (fun d => pass (D.sweptCapOriginalDart H d))
        right)
      (bankPassages L Q v after) rebracket.hom) :
    let printed := numberedBodyResidualRoster (cap.contour.remaining.toList.map edgeNumber,
        cap.contour.ports.map portNumber)
    ∃ close : tensorWord (kind ∘ D.sweptCapOriginalDart H) cap.contour.ports ⟶ tensorWord
        (kind ∘ D.sweptCapOriginalDart H) cap.contour.exteriorPorts,
      let opened : (chartOf u before.cut).1 ⟶ tensorWord (kind ∘ D.sweptCapOriginalDart H) right :=
        openWhiteBigonCap (W := (chartOf u before.cut).1) cap.contour (kind ∘ D.sweptCapOriginalDart H)
          (right := right) (leftDual := leftDual) sides (body.uncapped ≫ close)
      let old := (chartOf u before.cut).2.read (chartOf v after.cut).2 (opened ≫ rebracket.hom)
      let Id := (1 : Matrix I I ℂ)
      NumberedNaturalCap (kind ∘ D.sweptCapOriginalDart H) pairings cap.contour printed.2 close ∧
      printed.1 = (right.map portNumber ++ leftDual.map portNumber) ∧
      printed.2.length = cap.contour.remaining.card ∧
      after.left.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * before.left.operator ∧
      after.right.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * before.right.operator := by
  intro printed
  obtain ⟨close,action,order,count,naturality⟩ := body.exists_numberedClearedBankMap (bankPassages L Q u before) sides
    edgeNumber portNumber reads caps evaluation
  exact ⟨close,action,order,count,forward_bank_equations L Q u v before after _ (natural_comp naturality together)⟩

end SymPlGH.TwoSorted.NativeOccupiedCut
