module

public import SymPlGH.Even.Direct.Route.RouteLiveWalk
public import SymPlGH.Even.Direct.Route.RouteCupsOff
public import SymPlGH.Even.Direct.Route.RouteSortFrame
public import SymPlGH.Even.Direct.Route.RouteTDParts

/-!
# The live labellings of the walk of the route at the coupon image of the route

Lemmas 14.36 and 14.37, in the labelled frame of Section 13: `liveAgrees_routeWalkAt` at the coupon
image of the typed coupons of the route and the untyped
letters of its typed letters (`liveAgrees_routeWalkR`), and the cups of the owners off the rails
(`routeCupsOff_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)


section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The datum of the typed names of the route. -/
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The lifted letters of the route. -/
local notation "𝐋" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => routeDeco X (final x)
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => respellState (final x)
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed shapes
set_option hygiene false in
/-- The typed letters of the route have readers. -/
local notation "𝐡𝐩" => routeWalk_readerPos X M
set_option hygiene false in
/-- The coupon image of the route. -/
local notation "𝐈" => routeWalkImage X
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => routeCouponOutL X 𝐈 𝐡𝐩 (routeUntyped X (routeTyping X)) (routeWalk_hun X)
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts))
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1
  (phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
    (routeRecipeDatum X (final x)).cuts)

/-- **The coupon image of the typed coupons of the route** (Lemma 13.25). -/
abbrev routeWalkImage : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) :=
  routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
    (RingHom.id (routeLetters X).K.K) (fun _ => rfl)

/-- **The typed letters of the route have readers**: they have positive dimension. -/
theorem routeWalk_readerPos (M : MoritaLines (𝐓) (routeTD_laws X 𝐑)) : ∀ a, 0 < (𝐓).readerCount a :=
  fun a => readerCount_pos_of_dim (routeTD_laws X (routeTyping X)) M a (routeTD_dim_pos X (routeTyping X) (nameOf a))

/-- **A typed letter of the route has the readers of its untyped letter.** -/
theorem routeWalk_hun : ∀ b, (𝐓).readerCount b = (𝐓₀).readerCount (routeUntyped X 𝐑 b) :=
  fun b => (routeUntyped_readerCount X 𝐑 𝐟 𝐜 b).symm

/-- **Every live labelling of the text of the entry of a final state of the route reads the walk tuple at every tuple
of a domain, at the coupon image and the untyped letters of the route** (Section 13 and
Lemmas 14.36 and 14.37): `liveAgrees_routeWalkAt` at the coupon image of the typed
coupons of the route (`routeCouponImage`), the untyped letters of its typed letters (`routeUntyped`) and the cups
of the owners off the rails (`routeCupsOff_terminal`). -/
theorem liveAgrees_routeWalkR (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type} (final : ι → MacroState)
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑) (shapes : ∀ x, routeShapes X (final x))
    (x : ι) (hT : TerminalState (routeTable X 𝐑) (final x))
    {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐓₀).readerCount a ≤ d) (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a) (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x)) (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x)) {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (final x))
    (hports : PortsJunctionShapes (final x)) (hty : (final x).1.OwnersTyped)
    (htables : ∀ v ∈ (𝐏).1.2.2, ∀ r, v.1 = .inr r →
      LiftedLetters.TablesOKL (routeEx X) ((𝐃).words (𝐏)) 𝔠𝔲
          (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩 (d := d))
          (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋 (d := d))
        (routeTabOrig (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((𝐃).words (𝐏)))
        (routeTabSteps (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((𝐃).words (𝐏)))
        (recipeC (routeTableSide X).NT ((𝐃).words (𝐏)) ((𝐃).raOf (𝐏))
          ((𝐃).cutsAt (𝐏)) r))
    (hcapR : ∀ v ∈ (𝐏).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((𝐃).words (𝐏)) ((𝐃).raOf (𝐏)) (routeRail X)
        (routeEx X) 𝔠𝔲 r)
    (hoffOcc : ∀ v ∈ (𝐏).1.2.2, ∀ r, v.1 = .inr r →
      ∀ c ∈ recipeTriples r, (routeTableSide X).NT.listOne c.1 = false → ∀ k,
      (routeTableSide X).NT.occOf c.1 (((𝐃).words (𝐏)).word
        ((𝐃).raOf (𝐏) c.2.1)) (((𝐃).words (𝐏)).word
        ((𝐃).raOf (𝐏) c.2.2)) = some k →
      ∀ j < (match decoderLeg (routeTableSide X).NT ((𝐃).words (𝐏)) c.1
          ((𝐃).raOf (𝐏) c.2.2) k with
        | some _ => ((𝐃).segsAt (𝐏) ((𝐃).raOf (𝐏) c.2.2)).dropLast
        | none => (𝐃).segsAt (𝐏) ((𝐃).raOf (𝐏) c.2.2)).length,
        routeRail X (Expr.letterOf (𝐏).1.1 (c.2.2, j)) = false)
    (hTin : ∀ v ∈ (𝐏).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((𝐃).segsAt (𝐏) ((𝐃).raOf (𝐏) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((𝐃).segsAt (𝐏)) c.1
        ((𝐃).raOf (𝐏) c.2.1) ((𝐃).raOf (𝐏) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((𝐃).memOf (𝐏) v s).eval leaf fr = 1)
    {e₀ : OExpr (𝐓₀).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    (Dom : List (Fin d) → Prop) (A : List (Fin d) → SelAlg (𝐓)) (O : ∀ y, ℕ → (A y).Sel)
    (AR : List (Fin d) → SelAlg (𝐓)) (OR : ∀ y, ℕ → (AR y).Sel)
    (Q : ∀ y, CExpr (𝐓₀).signature → (A y).Sel → Prop)
    (hfit : ∀ y, Dom y → OracleFits (turnCoords (routeEx X) (routeLetterCup X) 𝐰𝐬) (A y) (O y) (Q y) 𝐜𝐅 0)
    (hcompatR : ∀ y, Dom y → ∀ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩) (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋) 1 𝐫𝐑
        y t' [] →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩) (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋) 1 𝐫𝐑
        y
        (oracleTurns hrT (AR y) (OR y) 𝐫𝐑 0) [])
    (hden : ∀ y, Dom y →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩) (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋) 1 𝐫𝐑
        y
        (oracleTurns hrT (AR y) (OR y) 𝐫𝐑 0) [] →
      oracleTurns hrT (A y) (O y) 𝐜𝐅 0 = oracleTurns hrT (AR y) (OR y) 𝐫𝐑 0) :
    ∀ y, Dom y → ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      Agrees code hr e₀ ℓ (wordCoords 𝐰𝐬 (routeEx X) (turnCoords (routeEx X) (routeLetterCup X) 𝐰𝐬) 𝐜𝐅)
        (oracleTurns hrT (A y) (O y) 𝐜𝐅 0) := fun y hy =>
  liveAgrees_routeWalkAt X M hML final hwf typed shapes x hT 𝐡𝐩 (routeUntyped X 𝐑)
    (routeWalk_hun X) (routeUntyped_lo X 𝐑 𝐟 𝐜 _) 𝐈 rfl code hr hrT hpos₀ hprobes
    hlabels hLCr hS Sh (routeCupsOff_terminal X hT hty (shapes x)) hdead hports hty
    htables hcapR hoffOcc hTin hE Dom A O AR OR Q hfit hcompatR
    hden y hy

end Route

end SymPlGH.Record.Direct
