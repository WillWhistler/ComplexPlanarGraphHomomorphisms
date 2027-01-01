module

public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.RouteSupportData

/-!
# The support witness of the record of the text at the route from the fold of its support

See Lemma 14.36 (the support witness of the record of the text on the tuples
of its variables), Lemma 14.36, with Lemma 12.4.

At the route the data of the fold over the rows of the nodes at the states of the inputs (`routeSupportData`) give a
fold of the support of the record of the text (`RowSupportData.supportFold`), whose witness program is a support
witness of the record at every input (`RouteWitnessAt.of_fold`): `RouteWitnessAt.of_routeSupport`.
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
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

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

/-- **The witness program of the fold of the support at the route is a support witness of the record of the text**
(Lemmas 12.4, 12.5 and 14.36): the fold of the data of the fold over the rows of the nodes at the states
of the inputs, from the root site with the twist `1` (`routeSupportData`, `RowSupportData.supportFold`,
`RouteWitnessAt.of_fold`). -/
theorem RouteWitnessAt.of_routeSupport (st : Input D → MacroState) (hq₀ : 0 < (routeTDatum X).slotWidth)
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    {M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ t, Fin ((routeTDatum X).slots t))}
    {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (routeTDatum X)} {Φ : Finset (routeTDatum X).sorts}
    {words : List GroupWordNode}
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth}
    {hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Φ) op}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)}
    {carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool} {island : CExpr ((𝐂₀).datum 𝐟 𝐜).signature → Bool}
    (RW : Input D → RouteWalkAt 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X))
      act (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
      (textLabelCode (routeTDatum X)) hrd hrL M τ 𝐗 Asel Φ words op hop couponOutL carries island)
    (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
        (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
      ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)
    (WL : WordLines M) (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws (routeTDatum X) (routeTwist X (routeTyping X)) act)
    (hT : TwistsLetters (routeTwist X (routeTyping X)) (routeLifted 𝐂 𝐟 𝐜 (routePerm X))
      (routeTD_laws X (routeTyping X)))
    (mate : ∀ x : Letter, routePerm X (x.1, !x.2) = (routePerm X x)⁻¹) (hA1 : routeTwist X (routeTyping X) 1 = 1)
    (hf₀ : ∀ z ∈ (𝐂₀).complexData.entries, (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (hf : ∀ z ∈ (𝐂).complexData.entries, (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    {dual : Fin (2 * (routeKeyData X (routeTyping X)).names.length) →
      Fin (2 * (routeKeyData X (routeTyping X)).names.length)}
    (hL : (routeLifted 𝐂 𝐟 𝐜 (routePerm X)).TotalLines M dual) {r₀ : ℕ} [NeZero r₀]
    (hqr : (routeTDatum X).slotWidth ≤ r₀) (dfl : Fin r₀) {E A' : Type} (eE : BitEncoding E) (eA : BitEncoding A')
    (FI : RouteFoldInputs 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) act
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) hrd hrL M τ 𝐗 Asel
      Φ words op hop couponOutL carries island (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st RW harity WL hsize hA
      hT mate hA1 hf₀ hf hL (InputBits D) hqr dfl eE eA)
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws) (hpos : ∀ a, 0 < routeReaders X a)
    (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hτ : SlotTwist (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTwist X (routeTyping X)) act (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) τ)
    (hΦall : ∀ x, (routeTDatum X).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    (hact1 : ∀ t, act t 1 = 1)
    (hR : TwistsReaders (routeTwist X (routeTyping X)) (routeLifted 𝐂 𝐟 𝐜 (routePerm X)) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
    (hS : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).ActsOnSorts (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) act)
    {couponOutLM : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)}
    (hco : ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (Hc : TypedCouponsOf 𝐂 (routePerm X) 𝐂₀) (malTsev : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hexp : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗 (RW x).ws (RW x).c)
    (RR : ∀ x, RouteRootAt (RW x)) :
    RouteWitnessAt X st :=
  RouteWitnessAt.of_fold X st hq₀ malTsev
    ((routeSupportData 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) act
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) hrd hrL M τ 𝐗 Asel
      Φ words op hop couponOutL carries island (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st RW harity WL hsize hA
      hT mate hA1 hf₀ hf hL (InputBits D) hqr dfl eE eA laws₀ hpos hcount hτ hΦall hτΦ couponLetters hact1 hR hS hco
      φK hφ Hc malTsev hfam hexp RR FI).supportFold 1)

end Route

end SymPlGH.Record.Direct
