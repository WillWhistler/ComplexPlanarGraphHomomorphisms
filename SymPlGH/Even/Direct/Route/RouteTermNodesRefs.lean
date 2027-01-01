module

public import SymPlGH.Even.Direct.Route.RouteTermNodesWord
public import SymPlGH.Even.Direct.Route.RouteTermRefsVisAll
public import SymPlGH.Even.Direct.TabNodeSortsReads

/-!
# The nodes read by the terms of the word nodes of the route

Lemmas 14.36 and 14.37, at the typed datum (Lemma 14.24).

The nodes of the program of the route passing the sort condition of the keys (`TabNodeSorts`) are closed under the
nodes read (`tabNodeSorts_of_reads`). When the node `0` passes it and the oracle of the reads of the walk refers only to
the empty node and to typed copies of such nodes, the terms of every word node of the term segment refer only to those
nodes at every tuple of the domain (`routeTermNodes_hrefsV`, by `routeTerm_refsInVis_td` at the facts `Fc` of the word
nodes and the root): the premise `hrefsV` of `routeTermNodes_word` at the nodes passing the sort condition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits LedgerOps WEnvL wenvLBits Tok WFrame wgFrBits LiftSt
  liftStBits colBits WRes wgRsBits NoDupRef)
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
set_option hygiene false in
/-- The lift group of the route. -/
local notation "𝐇𝐕" => Equiv.Perm (ClassVariant D DL DR C)
set_option hygiene false in
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
set_option hygiene false in
/-- The datum letters of the typed letters of the route. -/
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
set_option hygiene false in
/-- The untyped letters of the typed datum of the route. -/
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
set_option hygiene false in
/-- The readers of the untyped letters. -/
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
set_option hygiene false in
/-- The untyped letters of the lifts of the letters. -/
local notation "𝐡𝐮𝐧𝐥𝐨" => routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X)
set_option hygiene false in
/-- The readers of the typed letters. -/
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
set_option hygiene false in
/-- The readers of the lifted letters. -/
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
  (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
  (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
    Fin (routeTDatum X).slotWidth)
  (hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op)
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
    (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X))
  (carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool) (closeL : ℕ → Bool)
  (st : Input D → MacroState)
  (RW : Input D → RouteWalkAt 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL))

set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞 (st x)

variable (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝒟" x => RouteD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
  (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode (𝐂.datum
    𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries (isIslandC closeL)
  𝔞𝔯 RW harity x

/-! ### The programs of the segment of the terms -/

variable {lawsE : (𝐂.datum 𝐟 𝐜).Laws} {ME : MoritaLines (𝐂.datum 𝐟 𝐜) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ)
  (Gl : List ℕ) (act_e : Equiv.Perm (ClassVariant D DL DR C) → (𝐂.datum 𝐟 𝐜).Perms → (𝐂.datum 𝐟 𝐜).Perms)
  (envInP : Program ((Input D) × List (Fin (textLabelCount (routeTDatum X))))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
      EvenProg.TDBase Tb Gl)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (EvenProg.envLInBits Tb LB Gl (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (𝐗.letterOf x).val) {d₀ : ℕ}
  (code₀ : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀)

variable {lawsTL : (𝐂.datum 𝐟 𝐜).Laws} {MTL : MoritaLines (𝐂.datum 𝐟 𝐜) lawsTL} {hsizeTL : ∀ b, 0 < MTL.size b}
  {ΛL : Type} [CommGroup ΛL] {valL : ΛL →* (routeLetters X).K.Kˣ} (TbL : EvenTables MTL hsizeTL ΛL valL)
  (LBL : LedgerOps ΛL) (GlL : List ℕ)
  (leafRP leafOP : Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)) ×
      WFrame (LiftSt 𝐇𝐕 (𝐂.datum 𝐟 𝐜).Perms) (List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕))))
    (WRes (Fin MTL.blocks → TbL.Entry) (List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕))))
    (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)))
      (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕) (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕)))
    (wgRsBits (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕) TbL LBL))
  (islandColP : Program (WEnvL TbL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)) ×
      (WFrame (LiftSt 𝐇𝐕 (𝐂.datum 𝐟 𝐜).Perms) (List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕))) ×
      List (Tok (𝐂.datum 𝐟 𝐜) × (𝐇𝐕 × 𝐇𝐕)))) (Fin MTL.blocks → TbL.Entry)
    (prodBitEncoding (wenvLBits TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (routeTDatum X)))
      (prodBitEncoding (wgFrBits (liftStBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕) (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕))
        (aToksBits (𝐂.datum 𝐟 𝐜) 𝐇𝐕))) (colBits TbL LBL))
  (islandTokPL : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (envInPL : Program (Input D × List (Fin (textLabelCount (routeTDatum X))))
    (((CExpr (𝐂₀.datum 𝐟 𝐜).signature × DecoProgram) × List (Fin (textLabelCount (routeTDatum X)))) ×
      EvenProg.TDBase TbL GlL)
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (routeTDatum X)))))
    (EvenProg.envLInBits TbL LBL GlL (R₀ := 𝐂₀.datum 𝐟 𝐜) (d := textLabelCount (routeTDatum X))))
  (letterPL : Program (ℕ × Bool) ℕ PB NB) (letter_runL : ∀ x, letterPL.run x = (𝐗.letterOf x).val) {d₀L : ℕ}
  (code₀L : (𝐂₀.datum 𝐟 𝐜).Perms ↪ Fin d₀L) (CwL ewL : ℕ)

variable (KDP : Program (Input D) (List (Fin ((routeTDatum X).letters + 1))) (InputBits D)
    (kindListBits (routeTDatum X).letters))
  (frameP : Program (Input D) (RecordFrameCode (routeTDatum X).slotWidth) (InputBits D)
    (recordFrameCodeBits (routeTDatum X).slotWidth)) (hq₀ : 0 < (routeTDatum X).slotWidth)
  (stP : Program (Input D) MacroState (InputBits D) macroStateBits)
  (cutsP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (S : Input D → SharedPositions (𝐂₀.datum 𝐟 𝐜)) (mk : Input D → StartMarks)
  (PP : Program (Input D) DecoProgram (InputBits D) decoProgramBits)
  (MKP : Program (Input D) (List ((ℕ × ℕ) × ℕ)) (InputBits D)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program (Input D) (List GroupWordNode) (InputBits D) (listBitEncoding EvenProg.gwBits))
  (letterF : Program Letter (Fin (𝐂₀.datum 𝐟 𝐜).letters) PB (finBitEncoding (𝐂₀.datum 𝐟 𝐜).letters))
  {r₀ : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r₀)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r₀) (dfT : Fin r₀)


variable (e₀w : Input D → OExpr (𝐂₀.datum 𝐟 𝐜).signature [] []) (psw : Input D → List ℕ)
  (hEw : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
    some (⟨[], [], e₀w x⟩, psw x))


/-! ### The congruence of the labels of the segment of the terms -/

variable (pv : (x : Input D) → RouteTuples 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (le_refl _) 𝐗
    (RW x).ws (RW x).hE → ℕ → 𝔊)
  (TD : ∀ x, RouteLegTD 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL) RW TbL LBL GlL (routeUntyped X (routeTyping X))
    (fun b => (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) b).symm) leafRP leafOP islandColP islandTokPL (InputBits D) envInPL letterPL
    letter_runL code₀L CwL ewL (routeUntyped_lo X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X)) (routeActsOnSortsR X) (routeSlotTwistR X) x)
  (htl : ∀ x, (TD x).tl = 𝐭𝐥) (hloT : ∀ x, (TD x).loT = 𝐥𝐨𝐓)
  (hvals : ∀ x z, (TD x).vals z = fun h => (pv x z h).left)

set_option hygiene false in
/-- The nodes of the program of a context passing the sort condition of the keys at the start readers of the labels. -/
local notation "𝐍𝐒" => fun x => TabNodeSorts 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x)

set_option maxHeartbeats 260000 in
include e₀w psw hEw in
/-- **The terms of the word nodes of the term segment of the route refer only to the empty node and to typed copies of
nodes passing the sort condition of the keys, at every tuple of the domain** (Lemmas 14.36 and 14.37; the premise
`hrefsV` of `routeTermNodes_word`): the word token read at the reference tuple of the frame is the root of a leaf
reached by the walk, whose input and output read such nodes (`routeTerm_refsInVis_td`), the set being closed under the
nodes read (`tabNodeSorts_of_reads`), containing the node `0` (`hN0`) and containing the nodes the oracle of the reads
refers to (`hOr`). -/
theorem routeTermNodes_hrefsV (hcodes : ∀ x a, (𝒟 x) a → (routeWordCodesProgram X KDP).run (x, List.ofFn a) =
      List.ofFn ((RW x).cz ((𝕔 x) a)))
    (domFor : ∀ x, RecordFrameFor (𝒟 x) (frameP.run x)) (hPP : ∀ x, PP.run x = (TD x).P₀)
    (Fc : RouteTermSegFacts (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (laws := routeTD_laws X (routeTyping X))
      (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := 𝐡𝐫₀)
      (hq := le_refl _) (code := textLabelCode (𝐂.datum 𝐟 𝐜)) (hrd := hrd) (hrL := hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗)
      (Asel := SelAlg.explicit (routeTDatum X)) (Φ := Finset.univ) (words := []) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL) (arity := 𝔞𝔯) (RW := RW)
      (harity := harity) (Tb := TbL) (LB := LBL) (Gl := GlL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (leafRP := leafRP)
      (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokPL) (bits := InputBits D)
      (envInP := envInPL) (letterP := letterPL) (letter_run := letter_runL) (code₀ := code₀L) (Cw := CwL) (ew := ewL)
      (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS := routeActsOnSortsR X) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hcount := 𝐡𝐜𝐔) (hτ := routeSlotTwistR X)
      (st := routeWordLabelStarts X st mk PP) (tw := routeWordTwists X S st) (Γ := routeWordGroup X M st e₀w psw hEw)
      (hop' := hop) (pv := pv) (hlo := routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X)
      (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals) (tabP := routeWordWPT X PP))
    (hN0 : ∀ x, (𝐍𝐒) x 0)
    (hOr : ∀ x a off, RefsIn (fun j => j = 0 ∨ TypedNodeIn 𝐇𝐕 ((𝐍𝐒) x) j) (Fc.Or x a off)) :
    ∀ x p, p < ((routeTermRangeProgram X Tb LB Gl act_e envInP letterP letter_run code₀).run x).length →
      (routeTermWordProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL envInPL letterPL letter_runL code₀L CwL
        ewL KDP frameP hq₀).run (x, p) = true → ∀ nd : TermNodeData (R₀ := 𝐂₀.datum 𝐟 𝐜) 𝔞𝔯 x,
      (∀ z, (𝒟 x) z → (routeTermVisProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL envInPL letterPL
        letter_runL code₀L CwL ewL KDP).run ((x, List.ofFn z), p) = (nd.ρ, encTyped 𝔗 𝐮𝐧
          ((routeWordWPT X PP).run x) (nd.σin z), encTyped 𝔗 𝐮𝐧 ((routeWordWPT X PP).run x) (nd.σout z))) →
      ∀ z, (𝒟 x) z → RefsIn (fun j => j = 0 ∨ (j ≠ 0 ∧ (𝐍𝐒) x (addrNode 𝐇𝐕 j))) (nd.σin z) ∧
        RefsIn (fun j => j = 0 ∨ (j ≠ 0 ∧ (𝐍𝐒) x (addrNode 𝐇𝐕 j))) (nd.σout z) := by
  have hz0 : ∀ x, (routeTermZ0Program X frameP hq₀).run x =
      List.ofFn (frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x) := fun x =>
    frameRefProgram_run frameP _ x (domFor x).markers
  have hD0 : ∀ x z, (𝒟 x) z → (𝒟 x) (frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x) :=
    fun x _ hz => frameRef_mem frameP _ x (domFor x) hz
  have hyP : ∀ x a, (𝒟 x) a → (routeTermYP X KDP).run (x, List.ofFn a) = (x, List.ofFn ((RW x).cz ((𝕔 x) a))) :=
    fun x a ha => by rw [termYP_run, hcodes x a ha]
  have hwordP : ∀ x, (∃ z, (𝒟 x) z) → ∀ p, (routeTermWordProgram X carries TbL LBL GlL leafRP leafOP islandColP islandTokPL
      envInPL letterPL letter_runL code₀L CwL ewL KDP frameP hq₀).run (x, p) =
      (tdWordTokP TbL LBL GlL (𝐂₀.datum 𝐟 𝐜) 𝐇𝐕 (textLabelCount (𝐂.datum 𝐟 𝐜)) 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞 leafRP
        leafOP islandColP islandTokPL carries (InputBits D) envInPL 𝐗 letterPL letter_runL (textLabelCode (𝐂.datum 𝐟 𝐜))
        code₀L (moveRtProgram 𝔗 (routeReaders X) 𝐡𝐫₀ 𝐮𝐧 𝐡𝐮𝐧 𝔞) CwL ewL).run ((x, List.ofFn ((RW x).cz ((𝕔 x)
          (frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x)))), p) :=
    fun x hne p => by
      have hrow : (routeTermRowsProgram X frameP).run x = true := by
        rw [routeTermRowsProgram_run]
        obtain ⟨z, hz⟩ := hne
        obtain ⟨w, hw⟩ := (domFor x).frame.nonempty_of_nonempty z hz
        cases h : (frameP.run x).2 with
        | nil => rw [h] at hw; simp at hw
        | cons row rows => simp
      rw [routeTermWordProgram_run, hrow, Bool.true_and, termWordProgram_run, hz0 x, hcodes x _ (hD0 x _ hne.choose_spec)]
  have htabP : ∀ x, (routeWordWPT X PP).run x = wordPermTable 𝔗 𝐗 (RW x).ws := fun x => by
    simp only [routeWordWPT, Program.comp_run, CompileProg.eraseProgram_run]
    erw [wordPermTableProgram_run]
    rw [hPP x, ← (TD x).hws]
  have hN : ∀ x a c, (𝐍𝐒) x a → c < a → NodeReads (TD x).P₀ a c → (𝐍𝐒) x c := fun x a c ha hca hr => by
    rw [← hPP x] at hr
    exact tabNodeSorts_of_reads 𝔗 (𝐗).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) hca hr ha
  intro x p _ hw nd hvis
  have hne := routeTermWordProgram_guard (domFor := domFor) (x := x) (p := p) (h := hw) ..
  exact routeTerm_refsInVis_td (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
    (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (hq := le_refl _) (code := textLabelCode (𝐂.datum 𝐟 𝐜)) (hrd := hrd)
    (hrL := hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X)) (Φ := Finset.univ)
    (words := []) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL)
    (arity := 𝔞𝔯) (RW := RW) (harity := harity) (Tb := TbL) (LB := LBL) (Gl := GlL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧)
    (leafRP := leafRP) (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokPL) (bits := InputBits D)
    (envInP := envInPL) (letterP := letterPL) (letter_run := letter_runL) (code₀ := code₀L) (Cw := CwL) (ew := ewL)
    (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS := routeActsOnSortsR X) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hcount := 𝐡𝐜𝐔) (hτ := routeSlotTwistR X)
    (st := routeWordLabelStarts X st mk PP) (tw := routeWordTwists X S st) (Γ := routeWordGroup X M st e₀w psw hEw)
    (hop' := hop) (pv := pv) (hlo := routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X)
    (hinj := (routeTDatum X).sortFrame_label_injective (le_refl _) Finset.univ)
    (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals) (yP := routeTermYP X KDP) (hyP := hyP)
    (tabP := routeWordWPT X PP) (htabP := htabP) (I := Fc.I) (lo₀ := Fc.lo₀) (table₀ := Fc.table₀)
    (couponOut := Fc.couponOut) (cl := Fc.cl) (tr := Fc.tr) (trLabel := Fc.trLabel) (stripL := Fc.stripL)
    (lawsH := Fc.lawsH) (Or := Fc.Or) (Ir := Fc.Ir) (N := 𝐍𝐒) (hN := hN) (hOr := hOr) (hH := Fc.hH)
    (z₀ := fun x => frameRef frameP (⟨0, hq₀⟩ : Fin (routeTDatum X).slotWidth) (𝔞𝔯 x) x) (x := x) (hN0 := hN0 x)
    (hD0x := hD0 x _ hne.choose_spec) (p := p) (htok := (hwordP x hne p).symm.trans hw) (ρ := nd.ρ)
    (σi := nd.σin) (σo := nd.σout) (hvis := hvis)

end Route

end SymPlGH.Record.Direct
