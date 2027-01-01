module

public import SymPlGH.Even.Direct.Route.RouteLiveFamR
public import SymPlGH.Even.Direct.Route.RouteReplaySumBlind
public import SymPlGH.Even.Direct.Route.RouteReplayOccRead
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessWalk

/-!
# The live labellings of the walk of the route at a final state, the summed letters and the twists discharged

Section 12 and Lemmas 14.36 and 14.37, in the labelled frame
of Section 13: `liveAgrees_routeFamR` with the premises of the text discharged at the
route (`liveAgrees_routeWalkAt`): every occurrence of the expression of the entry is read or carries positions
(`routeExpr_occReadS`), the expression is blind to the summed letters over the network at the lifts
(`routeExpr_sumBlindC`), the typed old letters are lines at every lift (`routeTD_lineTest_old`), and the twists of the
route satisfy their laws and twist the letters and the readers (`routeTwist_laws`, `routeTD_twistsLetters`,
`routeTD_twistsReaders`), the twist of a lift fixing the unit (`routeAct_one`). The oracle of the walk, the
compatibility at the replay tuple and the agreement of the turn tuples are taken at every tuple of a domain, the
agreement where the replay tuple is compatible.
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

/-- **Every live labelling of the text of the entry of a final state of the route reads the walk tuple at every tuple
of a domain** (Section 13 and Lemmas 14.36 and 14.37):
`liveAgrees_routeFamR` with the occurrences read (`routeExpr_occReadS`), the expression blind to the summed letters
(`routeExpr_sumBlindC`), the typed old letters lines (`routeTD_lineTest_old`) and the twists of the route
(`routeTwist_laws`, `routeTD_twistsLetters`, `routeTD_twistsReaders`, `routeAct_one`), at the oracle of the walk and
the replay oracle of every tuple of the domain. -/
theorem liveAgrees_routeWalkAt (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type} (final : ι → MacroState)
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑) (shapes : ∀ x, routeShapes X (final x))
    (x : ι) (hT : TerminalState (routeTable X 𝐑) (final x))
    (hpos : ∀ a, 0 < (𝐓).readerCount a) (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x)) (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐓₀).readerCount a ≤ d) (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a) (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x)) (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x)) {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hcups : CupsOffAt (routeRail X) (final x))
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
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y t' [] →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y
        (oracleTurns hrT (AR y) (OR y) 𝐫𝐑 0) [])
    (hden : ∀ y, Dom y →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y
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
  liveAgrees_routeFamR X M (fun l a ha => routeTD_lineTest_old M hML _ l a ha) final hwf typed shapes x hT hpos un
    hun hunlo I hI code hr hrT (routeTwist_laws X 𝐑)
    (routeTD_twistsLetters X 𝐑 (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTD_laws X 𝐑))
    (routeTD_twistsReaders X 𝐑 (routePerm X) _ 𝐡𝐫) (routeAct_one X) hpos₀ hprobes hlabels hLCr hS Sh (shapes x)
    hcups hdead hports hty htables (fun _ => rfl) hcapR hoffOcc hTin
    (routeExpr_occReadS X 𝐩𝐜 (final x) hpos₀ _)
    (routeExpr_sumBlindC X M (fun l a ha => routeTD_lineTest_old M hML _ l a ha) final hwf typed shapes x hT
      hpos₀ hprobes hlabels hLCr hS Sh (shapes x))
    hE y (hfit y hy) (hcompatR y hy) (hden y hy)

end Route

end SymPlGH.Record.Direct
