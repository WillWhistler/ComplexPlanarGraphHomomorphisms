module

public import SymPlGH.Even.Direct.Route.RouteLiveWalkH
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkStripFits
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain

/-!
# The live labellings of the walks of the route at the family of inputs

Lemmas 14.36 and 14.37, in the labelled frame
of Section 13: the hypothesis `hliveA` of the parts of the support witness at the walks
of the route (`liveAgrees_routeWalkFam`), from `liveAgrees_routeWalkH` at every input over the compact program of the
cut graph of its respelled final state, the oracle of the walk fitting under the strip condition
(`rwOracleFits_strip`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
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
/-- The coupon image of the route. -/
local notation "𝐈" => routeWalkImage X
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
set_option hygiene false in
/-- The words of the cut graph of the respelled final state at an input. -/
local notation "𝐂𝐑𝐁" ξ:max => (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)).build
set_option hygiene false in
/-- The compact program of the walk at an input. -/
local notation "𝐏𝐟" ξ:max => compactProg (𝐂𝐑𝐁 ξ) (compactDecoW (respellState (p ξ))
  (slpChains (respellState (p ξ)) (S ξ)) (routeRecipeDatum X (p ξ)).cuts)
set_option hygiene false in
/-- The expression of the walk at an input. -/
local notation "𝐜𝐟" ξ:max => routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (p ξ))).1
  (phiTableW (fun _ => routeRecipeDatum X (p ξ)) (respellState (p ξ)) (slpChains (respellState (p ξ)) (S ξ))
    (routeRecipeDatum X (p ξ)).cuts)
set_option hygiene false in
/-- The word coordinates of the walk at an input. -/
local notation "𝐰𝐩𝐟" ξ:max => turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (𝐏𝐟 ξ))
set_option hygiene false in
/-- The selection algebra of the walk at an input and a tuple. -/
local notation "𝐀𝐰" ξ:max Y:max => decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl (𝐏𝐟 ξ))
  (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞
    (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) loT un hcount (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y)
set_option hygiene false in
/-- The oracle of the walk at an input and a tuple. -/
local notation "𝐎𝐰" ξ:max Y:max => rwOr (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) hreaders₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ)
  (Tmf ξ)
  (Wof ξ) (𝐰𝐩𝐟 ξ) Y
set_option hygiene false in
/-- The replay of the respelled final state at an input. -/
local notation "𝐫𝐑" ξ:max => compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (respellState (p ξ))
set_option hygiene false in
/-- The words of the replay of the respelled final state at an input. -/
local notation "𝐰𝐑" ξ:max => compressWords (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (respellState (p ξ))
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => routeCouponOutL X (routeWalkImage X) (routeWalk_readerPos X M) (routeUntyped X (routeTyping X))
  (routeWalk_hun X)

/-- **Every live labelling of the text of the entry of the walk of the route at every input reads the walk tuple**
(Section 13 and Lemmas 14.36 and 14.37): the hypothesis `hliveA` of the parts of the support witness at the walks of
the route, over the compact programs of the cut graphs of the respelled final states:
`liveAgrees_routeWalkH` at every input, at the oracle of the walk read through
the typed reading of the tuple (`rwDT`, `rwOr`), which fits the expression under the strip condition of the word
program (`rwOracleFits_strip`), against a replay oracle compatible with the compatible tuples of the replay whose turn
tuple is the walk tuple wherever it is compatible. -/
theorem liveAgrees_routeWalkFam (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type} (p : ι → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (TP : ι → TablePieces 𝐋𝐎 𝐓𝐒)
    (ss : ι → List CEnd) (rd : ι → ℕ → ℕ → List (ℕ × ℕ)) (S : ι → KeySLP)
    (hwf : ∀ x, ∀ v ∈ (p x).1.2.2, ∀ r, v.1 = .inr r → r.Within (p x).1.1.length)
    (typed : ∀ x, (p x).RouteTyped (routeTable X 𝐑) 𝐑) (shapes : ∀ x, routeShapes X (p x))
    (hT : ∀ x, TerminalState (routeTable X 𝐑) (p x)) (hprobes : ∀ x, ∀ q ∈ (p x).probes, q.Within (p x).1.1.length)
    (hlabels : ∀ x, OwnerLabels 𝐋𝐎 𝐓𝐒 (p x)) (hLCr : ∀ x, LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (p x))
    (hS : ∀ x, KeySLPOK (respellState (p x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (p x))) (S x))
    (hdead : ∀ x, DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (p x))
    (hports : ∀ x, PortsJunctionShapes (p x)) (hty : ∀ x, (p x).1.OwnersTyped)
    {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐓₀).readerCount a ≤ d) (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter) (loT : Letter → Fin (𝐓).letters)
    (un : Fin (𝐓).letters → Fin (𝐓₀).letters) (hcount : ∀ a, (𝐓₀).readerCount (un a) = (𝐓).readerCount a)
    (hreaders₀ : ∀ l a, (𝐓).readerCount ((𝐋).lo l a) = (𝐓₀).readerCount a)
    (mkf : ι → StartMarks) (Tmf : ι → List (ℕ × DecoSel (𝐓₀) ℕ)) (Wsf Wof : ι → List GroupWordNode)
    (D₀f : ι → List (Fin d) → DecoReading (𝐓₀))
    (e₀f : ι → OExpr (𝐓₀).signature [] []) (psf : ι → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (Dom : ι → List (Fin d) → Prop) (stripL : ℕ → Bool)
    (hfit : ∀ ξ, KindsFitC (R₀ := 𝐓₀) 𝐋 (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (𝐰𝐩𝐟 ξ) tl loT hreaders₀ (Tmf ξ) (𝐏𝐟 ξ)
      1 (𝐜𝐟 ξ) 0)
    (hQw : ∀ ξ Y, Dom ξ Y → WordNodesFit (R₀ := 𝐓₀) 𝐋 (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (fun _ J off =>
      StripPairW (eraseDecorated (𝐏𝐟 ξ)) stripL J (DecoSel.den (typedDecoProgram 𝐋 (routeEx X).letterOf tl (𝐏𝐟 ξ))
        (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
          (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) loT un hcount (routeSlotTwistR X)
          (𝐏𝐟 ξ) (𝐜𝐟 ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y)
        ((𝐎𝐰 ξ Y) off))) 1 (𝐜𝐟 ξ) 0)
    (AR : ι → List (Fin d) → SelAlg (𝐓)) (OR : ∀ ξ Y, ℕ → (AR ξ Y).Sel)
    (hcompatR : ∀ ξ Y, Dom ξ Y → ∀ t' : List (Fin d), t'.length = nTurns (routeEx X) (𝐰𝐑 ξ) 𝔠𝔲 (𝐫𝐑 ξ) →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) (𝐰𝐑 ξ)) (EvenProg.outPC 𝐋 (routeEx X) (𝐰𝐑 ξ))
        (routeEx X) (𝐰𝐑 ξ) 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) (routeWalk_readerPos X M))
        (routeLiftTabF X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) 𝐨𝐋) 1 (𝐫𝐑 ξ) Y t' [] →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) (𝐰𝐑 ξ)) (EvenProg.outPC 𝐋 (routeEx X) (𝐰𝐑 ξ))
        (routeEx X) (𝐰𝐑 ξ) 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) (routeWalk_readerPos X M))
        (routeLiftTabF X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) 𝐨𝐋) 1 (𝐫𝐑 ξ) Y
        (oracleTurns hrT (AR ξ Y) (OR ξ Y) (𝐫𝐑 ξ) 0) [])
    (hden : ∀ ξ Y, Dom ξ Y →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) (𝐰𝐑 ξ)) (EvenProg.outPC 𝐋 (routeEx X) (𝐰𝐑 ξ))
        (routeEx X) (𝐰𝐑 ξ) 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) (routeWalk_readerPos X M))
        (routeLiftTabF X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) 𝐨𝐋) 1 (𝐫𝐑 ξ) Y
        (oracleTurns hrT (AR ξ Y) (OR ξ Y) (𝐫𝐑 ξ) 0) [] →
      oracleTurns hrT (𝐀𝐰 ξ Y) (𝐎𝐰 ξ Y) (𝐜𝐟 ξ) 0 = oracleTurns hrT (AR ξ Y) (OR ξ Y) (𝐫𝐑 ξ) 0) :
    ∀ ξ Y, Dom ξ Y → ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount (e₀f ξ),
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 (e₀f ξ) ℓ →
      Agrees code hr (e₀f ξ) ℓ (psf ξ) Y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) (e₀f ξ) ℓ ≠ 0 →
      Agrees code hr (e₀f ξ) ℓ (wordCoords (eraseDecorated (𝐏𝐟 ξ)) (routeEx X) (𝐰𝐩𝐟 ξ) (𝐜𝐟 ξ))
        (oracleTurns hrT (𝐀𝐰 ξ Y) (𝐎𝐰 ξ Y) (𝐜𝐟 ξ) 0) := fun ξ Y hY =>
  liveAgrees_routeWalkH X M hML p hwf typed shapes ξ (hT ξ) code hr hrT hpos (hprobes ξ) (hlabels ξ) (hLCr ξ) (hS ξ)
    (𝐂𝐑𝐁 ξ) (hdead ξ) (hports ξ) (hty ξ) (hEf ξ) (Dom ξ) (fun Y => 𝐀𝐰 ξ Y) (fun Y => 𝐎𝐰 ξ Y) (AR ξ) (OR ξ)
    (fun Y J σ => StripPairW (eraseDecorated (𝐏𝐟 ξ)) stripL J
      (DecoSel.den (typedDecoProgram 𝐋 (routeEx X).letterOf tl (𝐏𝐟 ξ))
        (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
          (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) loT un hcount (routeSlotTwistR X)
          (𝐏𝐟 ξ) (𝐜𝐟 ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y) σ))
    (rwOracleFits_strip (C := routeTD X 𝐑) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := routeDatumAt X 𝐑)
      (A := routeTwist X 𝐑) (act := 𝔞) (readers := (𝐓₀).readerCount) (hreaders := 𝐡𝐫) (code := code) (X := routeEx X)
      (tl := tl) (loT := loT) (un := un) (hcount := hcount) (hreaders₀ := hreaders₀) (hτ := routeSlotTwistR X)
      (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := mkf ξ) (Tm := Tmf ξ) (Ws := Wsf ξ) (Wo := Wof ξ) (wp := 𝐰𝐩𝐟 ξ) (D₀ := D₀f ξ)
      stripL (hEf ξ) (hfit ξ) (Dom ξ) (hQw ξ))
    (hcompatR ξ) (hden ξ) Y hY

end Route

end SymPlGH.Record.Direct
