module

public import SymPlGH.Even.Direct.Route.RouteLiveFinal
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLetterFit
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Replay.ReplayReadingAt
public import SymPlGH.Even.Direct.TypingMarksTables
public import SymPlGH.Even.Direct.FinalStartMarks

/-!
# The live labellings of the walk of the route at a final state read the walk tuple

Section 12 and Lemma 14.37, in the labelled frame of
Section 13: the hypothesis `hlive` of the root of the walk of the route at the
expression of the entry of a final state over its compact program (`liveAgrees_routeFam`).

The expression of the entry is the compiled replay of the respelled state with its ports moved by the renaming table
(`routeExpr_decoFinalW`); the renamed ports carry the words of the replay in the compact program
(`portsMoved_compressDeco_compactProg`, `routePhiOfW_ports`). So `liveAgrees_routeFinal` applies at the renaming
table, and its turn coordinates are those of the compact program.

No node of the typing elimination starts a strand at a turn slot (`decoTypingNodeMarks_turns`, `finalM_turnMarks`), so
the start premise of the typed oracle of the compiled replay does not depend on the turn tuple
(`startPrem_finalM_typing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

section Starts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end Starts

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
walk tuple** (Section 13 and Lemma 14.37): `liveAgrees_routeFinal`
at the renaming table of the compact program, whose renamed ports carry the words of the compiled replay
(`portsMoved_compressDeco_compactProg`, `routePhiOfW_ports`), the expression of the entry being the moved replay
(`routeExpr_decoFinalW`). -/
theorem liveAgrees_routeFam (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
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
    (hcupT : ∀ w, readSlots (readCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (routeDatumAt X 𝐑).lo)).map
        (· + (1 + Expr.arity (wordCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w))))
    (hcapS : ∀ a, readSlots (𝔠𝔞 a) = [])
    (couponLettersL : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) k (g : (𝐓).Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (𝐨𝐋 ρ k g tu).letters = (routeRd X).signature.output k)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a) (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x)) (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x)) {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrcA : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (well : (𝐏).1.WellFormed) (opp : (𝐏).1.OppositeEnds)
    (hprog : ∀ e ∈ (𝐏).1.ribbonNames, (𝐃).addrOf 𝐏 e < ((𝐃).progOf 𝐏).length ∧
      (eraseDecorated ((𝐃).progOf 𝐏)).word ((𝐃).addrOf 𝐏 e) = macroWord (𝐏).1 e)
    (capN : CapsRead (routeEx X) 𝐰𝐑 𝔠𝔲 ((𝐃).addrOf 𝐏) ((𝐏).1.2.2.flatMap (·.2)))
    (hLC : LabelComponents Tab listOne tsrcA 𝐏) (hold : ∀ y ∈ drawingPositions (𝐏).1, OldPlace Tab 𝐏 y)
    (hlab : ∀ y ∈ drawingPositions (𝐏).1, (positionLabel 𝐏 y).isSome)
    (hrows : ∀ z ∈ eliminate ((𝐃).progOf 𝐏).length ((𝐃).addrOf 𝐏) (𝐏).1.ribbonNames.length
      (drawingNodes (𝐏).1 (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X 𝐑) (𝐃).progOf (𝐃).addrOf
        (𝐃).raOf (decoCapOf (routeTableSide X).NT 𝐃) 𝐏)), z.1 = [])
    (intlSides : MacroVertex → List (Bool × ℕ))
    (hint1 : ∀ v ∈ (𝐏).1.2.2, ∀ s ∈ intlSides v, ∀ w ∈ (𝐏).1.2.2, ∀ q ∈ w.2, s ≠ (q.2, q.1))
    (hint2 : (𝐏).1.2.2.Pairwise fun v w => ∀ s ∈ intlSides v, s ∉ intlSides w)
    (hv : ∀ v ∈ (𝐏).1.2.2, NodeStrandFactsL (routeEx X) 𝐰𝐑 ((𝐃).addrOf 𝐏) 𝔠𝔲 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos (d := d)) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋 (d := d)) tabOrig tabSteps
        Tab listOne tsrcA 𝐏
        (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X 𝐑) (𝐃).progOf (𝐃).addrOf (𝐃).raOf
          (decoCapOf (routeTableSide X).NT 𝐃) 𝐏)
        (nodeExprC (routeTableSide X).NT (routeTable X 𝐑) (𝐏).1.1 𝐰𝐑 ((𝐃).addrOf 𝐏) ((𝐃).raOf 𝐏)
          (decoCapOf (routeTableSide X).NT 𝐃 𝐏) v) v ∨
      OwnerFormL (𝐋) 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑) (routeEx X) 𝐰𝐑 𝔠𝔲
        𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos (d := d)) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋 (d := d))
        Tab listOne tsrcA 𝐏
        (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X 𝐑) (𝐃).progOf (𝐃).addrOf (𝐃).raOf
          (decoCapOf (routeTableSide X).NT 𝐃) 𝐏) (fun e => (macroWord (𝐏).1 e).length)
        (readIndex 𝐰𝐑 ((𝐃).addrOf 𝐏) (readEnd (compressDeco (𝐃).progOf (𝐃).addrOf 𝐏))
          (startPieces (𝐃).progOf (𝐃).addrOf 𝐏)) intlSides v)
    (ho : CExpr.OccReadS 𝐩𝐜 𝐜𝐅)
    (hbl : CExpr.SumBlindC ((𝐃𝐈).liftX 𝐜𝐩) 𝐰𝐬 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) 𝐜𝐅)
    {e₀ : OExpr (𝐓₀).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    {A : SelAlg (𝐓)} {O : ℕ → A.Sel} {AR : SelAlg (𝐓)} {OR : ℕ → AR.Sel} (y : List (Fin d))
    (ht : (oracleTurns hrT A O 𝐜𝐅 0).length =
      (wordCoords 𝐰𝐬 (routeEx X) (turnCoords (routeEx X) (routeLetterCup X) 𝐰𝐬)
        𝐜𝐅).length)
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
  have hcf := routeExpr_decoFinalW X (final x) hpos₀ (phiTableW (fun _ => routeRecipeDatum X (final x))
    (respellState (final x)) (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts)
  have hc0 := portsMoved_compressDeco_compactProg (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) Sh
    (fun a ha => routePhiOfW_ports X hT hprobes (typed x) hlabels hLCr hS a ha) _
    (addrsIn_decoFinalW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X (final x)) (respellState (final x))
      (routeEx X) (routeTable X 𝐑) hpos₀ (routeTable X 𝐑).transportLabel
      (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (routeRail X) (routeTableSide_listOneNode X))
  have hc : (𝐫𝐑).PortsMoved 𝐰𝐑 𝐰𝐬 (fun q => (phiOf (phiTableW (fun _ => routeRecipeDatum X (final x))
      (respellState (final x)) (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts) q.1, q.2)) :=
    cast (congrArg (fun c : CExpr (routeRd X).signature => c.PortsMoved 𝐰𝐑 𝐰𝐬 (fun q => (phiOf (phiTableW
      (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
      (routeRecipeDatum X (final x)).cuts) q.1, q.2))) (decoFinalW_fst_route X (final x) hpos₀)) hc0
  rw [hcf] at ho hbl hE ht hden ⊢
  exact liveAgrees_routeFinal X M hlineOld final hwf typed shapes x hT hpos un hun hunlo I hI code hr hrT hA hTw hR
    hact1 hcupT hcapS couponLettersL _ hc tabOrig tabSteps Tab listOne tsrcA well opp hprog capN hLC hold hlab hrows
    intlSides hint1 hint2 hv ho hbl hE y ht hcompatR hden

end Route

end SymPlGH.Record.Direct
