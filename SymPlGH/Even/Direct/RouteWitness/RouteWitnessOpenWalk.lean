module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Even.Direct.Route.RouteFamData
public import SymPlGH.Even.Direct.Route.RouteFamIr
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafInst
public import SymPlGH.Even.Direct.Route.RouteShapeAtRoute
public import SymPlGH.Even.Direct.Route.RouteLeafRefs
public import SymPlGH.Even.Direct.Route.RouteBlocksAligned
public import SymPlGH.Even.Direct.Route.RouteInputShape
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld
public import SymPlGH.Even.Direct.Elim.ElimOwnerRouteAnchors
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.Typed.TypedTableLinks
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute

/-!
# The oracle values, the strip values and the anchors of the walks of the route

See Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of
Lemmas 13.25 and 14.37.

Over a family of walks of the route indexed by the inputs, with the facts of every final state and the expression of
every walk expanding to a closed expression:

* the oracle values of every walk have the typed letters and the shapes of their word nodes
  (`routeWitnessOpen_hO`): the values of the merged table have the shapes of the oracle values at every word node
  (`routeShapeAt_route_inputs`), at the letter fit (`routeWalk_letterFit_route`) and the lifts of the nodes
  (`routeWalk_nodeLifts`) of the walk, so `routeOracleTyped_of_shapeAt` applies;
* at every strip of the island data, whose strip labels are the island strips of the route, the strip oracle values
  of every walk are read off the merged table (`routeWitnessOpen_hQs`): its value reads one run node forward and then
  backward (`routeStripKey_route`), with the letters of the strip word and its reversed dual word and the lifts of its
  turn coordinates from the right lift (`routeStripPre_of_fits`), a strip being no leaf and the turn coordinates of a
  table node the reader slots of its entry (`turnCoords_table_of_expandVars`);
* every end of an owner recipe off the rails is anchored (`routeWitnessOpen_hanc`, `ownerAnchor_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The turn coordinates of a table node -/

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The turn coordinates of a table node with an expansion are the reader slots of the expansion.** -/
theorem turnCoords_table_of_expandVars {X : CompressedExpansion R.signature} {ws : WordProgram}
    {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]} {l : ℕ}
    {s t : ℕ × Bool} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps)) :
    turnCoords X letterCup ws (.table l s t) = readSlots E.2.2 := by
  obtain ⟨e, he, rfl⟩ := table_of_expandVars hE
  exact turnCoords_table_of he

end Tables

/-! ## The anchors of the owners -/

section Anchors

/-- **Every end of an owner recipe off the rails is anchored** (Lemmas 14.23, 14.34 and 14.36; the condition `hanc`
of the data of the support witness): at a place of the target where its strand enters, at a free end where the strand
enters its letter, or at the first end of the cut letter of its circle (`ownerAnchor_cases`). -/
theorem routeWitnessOpen_hanc : ∀ {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    {p₁ : MacroState} {lab : ℕ → List LabelSeg} {r : Recipe}, r.addresses.Nodup → r.TablesOnce p₁.1.1 listOne tsrc →
    r.Typed p₁.1.1 → r.LabelTyped lab p₁.1.1 listOne tsrc → Expr.TablesContinue p₁.1.1 listOne tsrc r →
    (∀ a, rail (dualLetter a) = rail a) → ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions p₁.1.1 r →
    rail (Expr.letterOf p₁.1.1 e.1) = false →
    Expr.CutFree p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
        (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∧
      Expr.CutLinked p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) r
        (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) e ∧
      (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e).1 ∈
        Expr.positions p₁.1.1 r ∧
      ((Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e ∈
            Expr.tgtEnds p₁.1.1 r ∧
          Expr.endOut lab (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) =
            false) ∨
        Expr.FreeEnd p₁.1.1 listOne tsrc lab r
          (Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e) ∨
        ∃ x ∈ Expr.circleCutsOf p₁.1.1 listOne tsrc rail r,
          Expr.anchorOf p₁.1.1 listOne tsrc (Expr.ownerCut p₁.1.1 listOne tsrc rail r) lab r e = (x, false)) :=
  fun {_ _ _ _ _ _} hnd hOnce hTy hL hC hrail {_} hpos hoff =>
    ownerAnchor_cases hnd hOnce hTy hL hC hrail hpos hoff

end Anchors

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The strips of the route -/

/-- **An island strip of the route is no leaf of the island cores** (Lemma 14.37): its core kind is a strip. -/
theorem leafOfCore_of_routeStripL {l : ℕ} (h : routeStripL X l = true) :
    leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = false :=
  SymPlGH.Record.Direct.routeStripL_leaf X l h

/-- **The strip labels of the data of the island cores at the respelled final states of a replay are the island strips
of the route** (Lemma 14.37; `coreStripL_routeCoreOf`). -/
theorem routeIslandCReplayOld_stripL
    {laws : ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg (routeLetters X).K.K}
    {hB1 : B 1 = 1}
    {M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) laws}
    {hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
      coreGood (routeTable X (routeTyping X)) a →
        lineTest M ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true}
    {ι : Type} {final : ι → MacroState} {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ}
    {hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length}
    {typed : ∀ x, (final x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X)}
    {shapes : ∀ x, RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x)} :
    (routeIslandCReplayOld X hB1 M hlineOld final hwf typed shapes).stripL = routeStripL X :=
  coreStripL_routeCoreOf X

/-! ## Over the family of walks at the inputs -/

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => routeTD X (routeTyping X)
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "CR" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (p ξ)) (TP ξ) (ss ξ) (rd ξ)
local notation "𝐏𝐟" => routeFamPf X p hpos TP ss rd S
local notation "𝐜𝐟" => routeFamCf X p hpos S
local notation "𝐦𝐤𝐟" => routeFamMk X p
local notation "𝐓𝐦𝐟" => routeFamTm X p hpos TP ss rd S
local notation "𝐖𝐬𝐟" => routeFamWs X p hpos TP ss rd
local notation "𝐖𝐨𝐟" => routeFamWo X p hpos TP ss rd S
local notation "𝐰𝐩𝐟" => routeFamWp X p hpos TP ss rd S
local notation "𝐃₀𝐟" => routeFamD₀ X p hpos
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
  (routeTableSide X).table
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
local notation "PTX" => typedDecoProgram (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
  (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide
    X).table).letterOf 𝐭𝐥 (𝐏𝐟 ξ)
local notation "DTX" Y => rwDT 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) 𝐥𝐨𝐓 𝐮𝐧
  𝐡𝐜𝐔 (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐦𝐤𝐟 ξ) (𝐖𝐬𝐟 ξ) (𝐃₀𝐟 ξ) Y
local notation "RDX" Y => RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => (𝐂.datum 𝐟
  𝐜).LiftNatural (routeTD_laws X (routeTyping X))
  (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).dim (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).σ ((routeLiftedU 𝐂 𝐟 𝐜 (routePerm X)
    𝐂₀).passage (routeTD_laws X (routeTyping X)))
  (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀)
    (datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜)
    𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y
local notation "ORX" Y => rwOr 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
    := 𝐂₀.datum 𝐟 𝐜)
  𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table)
  𝐡𝐫₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (𝐓𝐦𝐟 ξ) (𝐖𝐨𝐟 ξ) (𝐰𝐩𝐟 ξ) Y
local notation "𝐈𝐫" ξ:max => routeFamIr X (p ξ) hpos (CR ξ) (S ξ) 𝐡𝐫₀
local notation "VAL" ξ:max Y:max => fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 ξ)
  (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X)
    (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) m).left

variable (p : Input D → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
  (TP : Input D → TablePieces LO TS) (ss : Input D → List CEnd) (rd : Input D → ℕ → ℕ → List (ℕ × ℕ))
  (S : Input D → KeySLP)

/-- **The oracle values of the walks of the route have the typed letters and the shapes of their word nodes**
(Lemmas 14.36 and 14.37; the condition `hO` of the data of the support witness): at the facts of the
final state of every walk, the expression of every walk expanding to a closed expression, the values of the merged
table split by the kinds of the word nodes have the shapes of the oracle values at every word node, the transports
included (`routeShapeAt_route_inputs`, at the letter fit `routeWalk_letterFit_route` and the lifts of the nodes
`routeWalk_nodeLifts`), so the oracle values have the typed letters and the shapes of their nodes
(`routeOracleTyped_of_shapeAt`). -/
theorem routeWitnessOpen_hO (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ)) :
    ∀ ξ, ∀ Y, (RDX Y) → RouteOracleTyped (R₀ := 𝐂₀.datum 𝐟 𝐜) TT PTX (DTX Y) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) (routeTableSide X).table
      (eraseDecorated (𝐏𝐟 ξ)) (routeTable X (routeTyping X)).transportLabel 𝐥𝐨𝐓 𝐭𝐥 (ORX Y) ((𝐈𝐫 ξ) Y) 1 (𝐜𝐟 ξ) 0 := by
  intro ξ Y _
  have hnl := routeWalk_nodeLifts X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd (VAL ξ Y) 1 (hEf ξ)
  have hlet := routeWalk_letterFit_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd (routeTL X) 1
  have hshape := routeShapeAt_route_inputs X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd (routeTL X) (hreaders := 𝐡𝐫₀)
    (routeSlotTwistR X).act (routeSlotTwistR X).mul 𝐭𝐥 (routeTL_mate X) (routeWord_hdual X) (VAL ξ Y)
    (liftLeaf (routeTL X) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeTL X) (routeEx X)
      (eraseDecorated (𝐏𝐟 ξ))) (𝐜𝐟 ξ) Y) (leafOfCore CO) hlet hnl
  exact routeOracleTyped_of_shapeAt (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
    (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    (code := textLabelCode (routeTDatum X)) (hd₀ := 𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (rail := routeRail X)
    (table₀ := (routeTableSide X).table) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀)
    (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ) (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ)
    (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (trLabel := TLab) (Ir := 𝐈𝐫 ξ) (hmate := routeWord_hmate X)
    (hdual := routeWord_hdual X) (Y := Y)
    (capOK := fun q => railWord (routeRail X) (portWordAt (eraseDecorated (𝐏𝐟 ξ)) q) = false) (hshape := hshape)

/-- **The strip oracle values of the walks of the route** (Lemmas 14.36 and 14.37; the condition `hQs` of the data
of the support witness) at data of the island cores whose strip labels are the island strips of the route
(`routeIslandCReplayOld_stripL`): at the facts of the final state of every walk, the expression of every walk expanding
to a closed expression, at every island strip off the transport the merged value reads one run node forward and then
backward (`routeStripKey_route`), with the letters of the strip word and its reversed dual word, the strip word of good
letters, and the lifts of its turn coordinates from the right lift (`routeStripPre_of_fits`, at the letter fit and the
lifts of the nodes of the walk, a strip being no leaf); so the strip oracle values are read off the merged table
(`routeStripFits_of_stripOracle`). -/
theorem routeWitnessOpen_hQs (hst : ∀ ξ, RouteFamStates X (p ξ) (S ξ) (ss ξ) (rd ξ))
    (e₀f : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psf : Input D → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars 𝐗 (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    {Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐂.datum 𝐟 𝐜).Reg (𝐂.datum 𝐟 𝐜).Reg (routeLetters X).K.K}
    {M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))} {Tr : ReplayTable (routeLetters X).K.K}
    {NT : NodeTables (𝐂₀.datum 𝐟 𝐜).signature} {states : Set MacroState}
    (Dᵢ : RouteIslandC 𝐂₀ 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) Bm M (routeRail X) (routeTableSide
      X).table Tr NT states) (hDs : Dᵢ.stripL = routeStripL X) :
    ∀ ξ, ∀ Y, (RDX Y) → RouteStripFits Dᵢ (eraseDecorated (𝐏𝐟 ξ)) (routeTable X (routeTyping X)).transportLabel PTX
      (DTX Y) (ORX Y) (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (𝐜𝐟 ξ) := by
  intro ξ Y _
  have hsl : ∀ l, Dᵢ.stripL l = true → routeStripL X l = true := fun l h => by rw [← hDs]; exact h
  have hkey₀ := routeStripKey_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (ss ξ) (rd ξ) (routeTL X)
  have hnl := routeWalk_nodeLifts X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd (VAL ξ Y) 1 (hEf ξ)
  have hlet := routeWalk_letterFit_route X (hst ξ).hT (hst ξ).hprobes (hst ξ).typed (hst ξ).hlabels (hst ξ).hLC
    (hst ξ).hcaps (hst ξ).hcups hpos (hst ξ).hS (TP ξ) (hst ξ).hss (hst ξ).hrd (routeTL X) 1
  have hpre := routeStripPre_of_fits (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (hd₀ := 𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (rail := routeRail X) (table₀ := (routeTableSide X).table) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (wp := 𝐰𝐩𝐟 ξ)
    (trLabel := TLab) (M := M) (D := Dᵢ) (Tm₀ := (routeFamMerged X p hpos TP ss rd S ξ).1) (val := VAL ξ Y)
    (isLeaf := leafOfCore CO) (hE₀ := hEf ξ)
    (hleafS := fun l h => leafOfCore_of_routeStripL X (hsl l h))
    (hwpS := fun _ _ _ _ _ hE _ => turnCoords_table_of_expandVars hE) (hfitL := hlet) (hnl := hnl)
  exact routeStripFits_of_stripOracle (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
    (readers := routeReaders X) (hreaders := routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X))
    (code := textLabelCode (routeTDatum X)) (hd₀ := 𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (rail := routeRail X)
    (table₀ := (routeTableSide X).table) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀)
    (hτ := routeSlotTwistR X) (P := 𝐏𝐟 ξ) (c := 𝐜𝐟 ξ) (mk := 𝐦𝐤𝐟 ξ) (Tm := 𝐓𝐦𝐟 ξ) (Ws := 𝐖𝐬𝐟 ξ) (Wo := 𝐖𝐨𝐟 ξ)
    (wp := 𝐰𝐩𝐟 ξ) (D₀ := 𝐃₀𝐟 ξ) (trLabel := TLab) (M := M) (D := Dᵢ) (hlo := routeWord_hlo X)
    (hmate := routeWord_hmate X) (hdual := routeWord_hdual X) (Tm₀ := (routeFamMerged X p hpos TP ss rd S ξ).1)
    (hTm := by rw [hDs]; rfl) (Y := Y)
    (hkey := by
      refine WordNodesFit.mono (fun _ _ _ h l a b hJ hs hne => ?_) 1 _ 0 hkey₀
      exact h l a b hJ (by rw [coreStripL_routeCoreOf X]; exact hsl l hs) hne) (hpre := hpre)

end Route

end SymPlGH.Record.Direct
