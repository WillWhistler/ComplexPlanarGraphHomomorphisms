module

public import SymPlGH.Even.Direct.Route.RouteTermSegRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkStartsExpand

/-!
# The facts of the word nodes at the route along a common closed expansion

Section 14, Lemmas 14.36 and 14.37, at the lifts of the letters (Lemma 14.24).

`routeTermSegFactsExpand` gives `RouteTermSegFacts` at the programs of the route when the walk reads an expression
whose closed expansion is that of the text of the state (`hEW`), not the expression of the text itself. The values of
the group words at the cast tuples are those of the route (`hpvW`), and the subgroup of the walk is the subgroup of
the text (`routeWordGroup_eq_walk`, `textListGroup_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (permsBits LedgerOps WEnvL wenvLBits Tok WFrame wgFrBits LiftSt
  liftStBits colBits WRes wgRsBits)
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

without_info_trees
set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
without_info_trees
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
without_info_trees
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
without_info_trees
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
without_info_trees
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
without_info_trees
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)
without_info_trees
set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
without_info_trees
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
without_info_trees
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
without_info_trees
set_option hygiene false in
/-- The twisted product of the slot permutations of the route by its lifts. -/
local notation "𝔊" => (routeTDatum X).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
without_info_trees
set_option hygiene false in
/-- The lift group of the route. -/
local notation "𝐇𝐕" => Equiv.Perm (ClassVariant D DL DR C)
without_info_trees
set_option hygiene false in
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
without_info_trees
set_option hygiene false in
/-- The datum letters of the typed letters of the route. -/
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
without_info_trees
set_option hygiene false in
/-- The untyped letters of the typed datum of the route. -/
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
without_info_trees
set_option hygiene false in
/-- The readers of the untyped letters. -/
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
without_info_trees
set_option hygiene false in
/-- The untyped letters of the lifts of the letters. -/
local notation "𝐡𝐮𝐧𝐥𝐨" => routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X)
without_info_trees
set_option hygiene false in
/-- The readers of the typed letters. -/
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
without_info_trees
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

without_info_trees
set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞𝔯" => fun x => textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X))
  (RecordCodeLegs.ofSlots (𝐂.datum 𝐟 𝐜) (le_refl _) (routeTD_laws X (routeTyping X))) 𝐗 (EvenDatumCore.routeWordsC
    (routeCutsOf X)) 𝐞 (st x)

variable (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
      (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
      (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)

without_info_trees
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping
  X)) 𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) (textLabelCode
    (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL carries
  (isIslandC closeL) 𝔞𝔯 RW harity x
without_info_trees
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


set_option maxHeartbeats 1600000 in
include e₀w psw hEw in
/-- **The facts of the word nodes and of the root of the walk at the route along a common closed expansion**
(proof of Lemma 14.36; Lemmas 14.24 and 14.37): `RouteTermSegFacts` from its producers when the walk has the closed
expansion of the text of the state (`hEW`) and the values of the group words at the cast tuples are those of the route
(`hpvW`); the occurrence pairs of the root lie in the subgroup of the text, which is the subgroup of the walk
(`routeWordGroup_eq_walk`, `textListGroup_congr`). -/
def routeTermSegFactsExpand (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b)
    (hPP : ∀ x, PP.run x = (TD x).P₀)
    (hκT : ∀ x, (TD x).κ = routeKappaL 𝔗 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) (mk x)
      (S x).words (TD x).P₀)
    (hEW : ∀ x, CExpr.expandVars 𝐗 (RW x).ws (RW x).c = some (⟨[], [], e₀w x⟩, psw x))
    (hpvW : ∀ x a h, (𝒟 x) a → pv x ((𝕔 x) a) h = routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x a h)
    (hpvΓ : ∀ x z h, (𝒟 x) z → routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z h ∈ routeWordGroup X M st e₀w psw hEw x)
    (hword : ∀ x h (z₁ z₂ z₃ : Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth), (𝒟 x) z₁ → (𝒟 x) z₂ → (𝒟 x) z₃ →
      hop.Commutes (pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₁ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₂ h),
        pairList (routeSlotTwistR X) (le_refl _) (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x z₃ h),
        pairList (routeSlotTwistR X) (le_refl _)
          (routeWordPV X 𝔞𝔯 stP cutsP NTP KDP S x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hG : ∀ x, (RW x).G = occPermitted 𝔗 𝐗 (RW x).ws (RW x).outP (RW x).hE M
      (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
    {mat : ∀ k, Matrix (WordIdx (𝔗).dim ((𝐂₀.datum 𝐟 𝐜).signature.output k))
      (WordIdx (𝔗).dim ((𝐂₀.datum 𝐟 𝐜).signature.input k)) (routeLetters X).K.K}
    (I : (𝔗).CouponImage mat) (lo₀ : Letter → Fin (𝐂₀.datum 𝐟 𝐜).letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr (𝐂₀.datum 𝐟 𝐜).signature (u.map lo₀) (v.map lo₀)))
    (hposT : ∀ a, 0 < (routeTDatum X).readerCount a)
    (cl : ℕ → Fin (routeTDatum X).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (stripL : ℕ → Bool)
    (lawsH : (routeTDatum X).Laws)
    (Or Ir : (x : Input D) → (Fin (𝔞𝔯 x) → Fin (routeTDatum X).slotWidth) → ℕ →
      DecoSel (routeTDatum X) (routeTDatum X).Perms)
    (hO : ∀ x z off, EvenProg.NoDupRef (Or x z off))
    (couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = (𝐂₀.datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = (𝐂₀.datum 𝐟 𝐜).signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), (𝔗).σ (𝐮𝐧 (cl (trW tr Y N))) = 1)
    (Sg : CouponSignature (𝐂₀.datum 𝐟 𝐜).letters) :=
  fun hJ₀ hH =>
  have hrc : ∀ u v : Fin (routeTDatum X).letters, 𝐮𝐧 u = 𝐮𝐧 v →
      (routeTDatum X).readerCount u = (routeTDatum X).readerCount v := fun u v huv =>
    (𝐡𝐮𝐧 u).trans ((congrArg (routeReaders X) huv).trans (𝐡𝐮𝐧 v).symm)
  (RouteTermSegFacts.ofFacts
    (hinj := (routeTDatum X).sortFrame_label_injective (le_refl _) Finset.univ)
    (htab := fun x z => routeTermSeg_htab X M hrd hrL op hop couponOutL carries closeL st RW harity TbL LBL GlL
      leafRP leafOP islandColP islandTokPL envInPL letterPL letter_runL code₀L CwL ewL PP pv TD hPP x z)
    (hsd := routeWord_hsd X)
    (hκ := fun x i u h => routeTermSeg_hκ (hPP := hPP) (hκT := hκT) (x := x) (i := i) (u := u) (h := h) ..)
    (hleafU := fun x c hc hk _ _ hE => routeTermSeg_hleafU (x := x) (c := c) (hc := hc) (hk := hk) (hE := hE) ..)
    (mat := mat) (I := I) (lo₀ := lo₀) (table₀ := table₀) (couponOut := kindCouponOut (routeTDatum X) hposT) (cl := cl)
    (tr := tr) (trLabel := trLabel) (stripL := stripL) (lawsH := lawsH) (Or := Or) (Ir := Ir) (hO := hO)
    (couponLetters := couponLetters) (hcl := hcl)
    (hcU := fun k g su hsu => kindCouponOut_map_letters (routeTDatum X) hposT 𝐮𝐧 hrc k g su hsu)
    (hc_l := fun k g g' su su' h hsu => kindCouponOut_letters_eq (routeTDatum X) hposT 𝐮𝐧 hrc k g g' su su' h hsu)
    (hΓ := fun x zs hzs _ w h => by
      rw [hpvW x (zs w) h (hzs w)]
      exact hpvΓ x (zs w) h (hzs w))
    (hpvr := fun x zs hzs _ w h => routeTermSeg_hpvr (hst := hst) (hcutsP := hcutsP) (hb := hb) (hpvW := hpvW) (x := x)
      (zs := zs) (hzs := hzs) (w := w) (h := h) ..)
    (hpv4 := fun x zs hzs h3 h => routeTermSeg_hpv4 (hpvW := hpvW) (hword := hword) (x := x) (zs := zs) (hzs := hzs)
      (h3 := h3) (h := h) ..)
    (hJ₀ := hJ₀)
    (hO₀ := fun x zs hzs h3 => routeTermSeg_occPairs4 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀
    (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
    (textLabelCode (𝐂.datum 𝐟 𝐜)) hrd hrL M 𝔱𝔰 𝐗 (SelAlg.explicit (routeTDatum X)) Finset.univ [] op hop couponOutL
    carries (isIslandC closeL) 𝔞𝔯 RW harity (routeSlotTwistR X) hop (routeMat (routeDatumAt X (routeTyping X)) 𝐟 𝐜) rfl
      hG (fun x => (TD x).P₀) (fun x => (TD x).hws) (fun x => (TD x).hinP) (fun x => (TD x).houtP)
      (fun x => routeWordGroup X M st e₀w psw hEw x)
      (fun x => (routeWordGroup_eq_walk X M st e₀w psw hEw x (hEW x)).trans
        (textListGroup_congr (hws := rfl) (hc := rfl) (hout := by rw [(TD x).houtP, (TD x).hws]) ..))
      x zs hzs h3)
    (hH := hH) (hΦall := fun _ => Finset.mem_univ _)
    (hτΦ := fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (hact1 := fun t => copySlotConj_apply_one (u := t) ..) (S := Sg) :
    RouteTermSegFacts (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (laws := routeTD_laws X (routeTyping X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act := 𝔞)
    (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (hq := le_refl _) (code := textLabelCode (𝐂.datum 𝐟 𝐜)) (hrd := hrd)
    (hrL := hrL) (M := M) (τ := 𝔱𝔰) (X := 𝐗) (Asel := SelAlg.explicit (routeTDatum X)) (Φ := Finset.univ) (words := [])
    (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := isIslandC closeL) (arity := 𝔞𝔯)
    (RW := RW) (harity := harity) (Tb := TbL) (LB := LBL) (Gl := GlL) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (leafRP := leafRP)
    (leafOP := leafOP) (islandColP := islandColP) (islandTokProgram := islandTokPL) (bits := InputBits D) (envInP := envInPL)
    (letterP := letterPL) (letter_run := letter_runL) (code₀ := code₀L) (Cw := CwL) (ew := ewL) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
    (hS := routeActsOnSortsR X) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hcount := 𝐡𝐜𝐔) (hτ := routeSlotTwistR X)
    (st := routeWordLabelStarts X st mk PP) (tw := routeWordTwists X S st) (Γ := routeWordGroup X M st e₀w psw hEw)
    (hop' := hop) (pv := pv) (hlo := routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X)
    (TD := TD) (htl := htl) (hloT := hloT) (hvals := hvals) (tabP := routeWordWPT X PP))

end Route

end SymPlGH.Record.Direct
