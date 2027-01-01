module

public import SymPlGH.Even.Direct.Route.RouteLiveFam
public import SymPlGH.Even.Direct.Route.RouteNodesHv
public import SymPlGH.Even.Direct.Route.RouteReplayInputs
public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.Route.RouteTypedSide
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadSlots
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag

/-!
# The live labellings of the walk of the route at a final state, the anchoring discharged

Section 12 and Lemma 14.37, in the labelled frame of
Section 13: `liveAgrees_routeFam` with the premises of the anchoring of the replay
over the network at the lifts discharged at the route (`liveAgrees_routeFamR`): the drawing facts of the respelled
terminal state (`routeReplay_drawingFacts`), the caps read at the ports (`CutGraph.capsRead_route`), the strands of the
nodes in order at the lifts (`routeNodes_hv`, no owner in the internal form, so no internal sides), and the letters of
the coupon outputs at the lifts (`letters_couponOutLOf`, `typedCouponOut_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns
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
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => routeCouponOutL X I hpos un hun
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

/-- **Every live labelling of the text of the entry of a final state of the route over its compact program reads the
walk tuple, the anchoring of the replay discharged** (Section 13 and Lemma 14.37):
`liveAgrees_routeFam` over the table of the route, with the drawing facts of the respelled
terminal state (`routeReplay_drawingFacts`), its caps read (`CutGraph.capsRead_route`), the strands of its nodes in
order at the lifts (`routeNodes_hv`), the letters of the coupon outputs at the lifts (`letters_couponOutLOf`) and the
reader slots of the read cups and the letter caps (`readSlots_readCup`, `readSlots_letterCapOf`);
the turn tuple of a fitting oracle has one label per word coordinate (`length_oracleTurns`, `length_wordCoords`). -/
theorem liveAgrees_routeFamR (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hlineOld : ∀ l (a : Fin (2 * (𝛋).names.length)), coreGood (routeTable X 𝐑) a → lineTest M ((𝐋).lo l a) = true)
    {ι : Type} (final : ι → MacroState) {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, RouteOwnerShapes (routeTable X 𝐑)
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) 𝐑 rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
    (x : ι) (hT : TerminalState (routeTable X 𝐑) (final x))
    (hpos : ∀ a, 0 < (𝐓).readerCount a) (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x)) (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐓₀).readerCount a ≤ d) (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hA : TwistLaws (𝐓) (routeTwist X 𝐑) 𝔞) (hTw : TwistsLetters (routeTwist X 𝐑) (𝐋) (routeTD_laws X 𝐑))
    (hR : TwistsReaders (routeTwist X 𝐑) (𝐋) (𝐓₀).readerCount 𝐡𝐫) (hact1 : ∀ t, 𝔞 t 1 = 1)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a) (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x)) (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x)) {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hshapes : routeShapes X (final x)) (hcups : CupsOffAt (routeRail X) (final x))
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (final x))
    (hports : PortsJunctionShapes (final x)) (hty : (final x).1.OwnersTyped)
    (htables : ∀ v ∈ (𝐏).1.2.2, ∀ r, v.1 = .inr r →
      LiftedLetters.TablesOKL (routeEx X) ((𝐃).words (𝐏)) 𝔠𝔲 (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos (d := d))
          (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋 (d := d))
        (routeTabOrig (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((𝐃).words (𝐏)))
        (routeTabSteps (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          ((𝐃).words (𝐏)))
        (recipeC (routeTableSide X).NT ((𝐃).words (𝐏)) ((𝐃).raOf (𝐏))
          ((𝐃).cutsAt (𝐏)) r))
    (hrl : ∀ a, (routeTableSide X).NT.readLetter a = (routeEx X).letterOf a)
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
    (ho : CExpr.OccReadS 𝐩𝐜 𝐜𝐅)
    (hbl : CExpr.SumBlindC ((𝐃𝐈).liftX 𝐜𝐩) 𝐰𝐬 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) 𝐜𝐅)
    {e₀ : OExpr (𝐓₀).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    {A : SelAlg (𝐓)} {O : ℕ → A.Sel} {AR : SelAlg (𝐓)} {OR : ℕ → AR.Sel} (y : List (Fin d))
    {Q : CExpr (𝐓₀).signature → A.Sel → Prop}
    (hfit : OracleFits (turnCoords (routeEx X) (routeLetterCup X) 𝐰𝐬) A O Q 𝐜𝐅 0)
    (hcompatR : ∀ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y t' [] →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y
        (oracleTurns hrT AR OR 𝐫𝐑 0) [])
    (hden : (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y
        (oracleTurns hrT AR OR 𝐫𝐑 0) [] →
      oracleTurns hrT A O 𝐜𝐅 0 = oracleTurns hrT AR OR 𝐫𝐑 0) :
    ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      Agrees code hr e₀ ℓ (wordCoords 𝐰𝐬 (routeEx X) (turnCoords (routeEx X) (routeLetterCup X) 𝐰𝐬) 𝐜𝐅)
        (oracleTurns hrT A O 𝐜𝐅 0) := by
  have hF := routeReplay_drawingFacts X hT hprobes (typed x) hlabels hLCr
  refine liveAgrees_routeFam X M hlineOld final hwf typed shapes x hT hpos un hun hunlo I hI code hr hrT hA hTw hR
    hact1
    (fun w => readSlots_readCup (R := 𝐓₀) (routeDatumAt X 𝐑).lo 𝔠𝔲
      (forced_letterCupOf (R := 𝐓₀) ((routeDatumAt X 𝐑).datum_laws (routeDatum_rangeSection X 𝐑)
        (routeLetters X).conj_emb) (routeDatumAt X 𝐑).lo ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜))) w)
    (fun a => readSlots_letterCapOf (R := 𝐓₀) (routeDatumAt X 𝐑).lo
      ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a)
    (fun ρ k g tu htu => letters_couponOutLOf 𝐋 (𝐓₀).readerCount 𝐡𝐫 un hun I
      (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) hunlo (typedCouponOut_letters (routeTD X 𝐑) 𝐟 𝐜 hpos) ρ k g tu htu)
    hpos₀ hprobes hlabels hLCr hS Sh
    (routeTabOrig (routeTable X 𝐑).transportLabel (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) 𝐰𝐑)
    (routeTabSteps (routeTable X 𝐑).transportLabel (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) 𝐰𝐑)
    (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 hF.1 hF.2.1 hF.2.2.1
    (CutGraph.capsRead_route X hT hprobes ((routeDatumAt X 𝐑).datum_laws (routeDatum_rangeSection X 𝐑)
      (routeLetters X).conj_emb) _)
    hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1 (hF.2.2.2.2.2.2 _) (fun _ => []) (by simp)
    (List.pairwise_of_forall fun _ _ _ hs => absurd hs List.not_mem_nil)
    (fun v hv => Or.inl (routeNodes_hv X 𝔠𝔲 (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos (d := d))
      (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋 (d := d)) (routeTable X 𝐑) (routeTable X 𝐑) hT hprobes (typed x) hlabels
      hLCr hshapes hcups hdead hports hty htables hrl hcapR hoffOcc hTin v hv))
    ho hbl hE y ((length_oracleTurns (hr := hrT) 𝐜𝐅 0 hfit).trans
      (length_wordCoords (ws := 𝐰𝐬) (X := routeEx X) 𝐜𝐅).symm) hcompatR hden

end Route

end SymPlGH.Record.Direct
