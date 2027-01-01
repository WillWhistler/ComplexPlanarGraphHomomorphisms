module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFold
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteFullRowBank
public import SymPlGH.Evaluation.Odd.Record.TypedSorts

/-!
# The support witness of the record of the text at the route from the walk of the route

See Lemma 14.36, with Lemma 12.4, read in the labelled frame of Lemmas 13.19, 13.25, 13.27 and 14.37.

The support witness of the fold of the support at the route (`RouteWitnessAt.of_routeSupport`) at the data of the
route: the twist laws, the twists of the letters and of the readers, the slot twist at the readers of the untyped
letters, the duals of the letter permutations, the entries of the cores in the range of the section, the total lines
of the Morita lines total on the old letters, the typed coupons, and the Mal'tsev operation of a slot operation
(`RouteWitnessAt.of_routeWalk`).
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

section Readers

variable {L₀ : ExactFieldPresentation} {Rd : RecordDatum L₀} {nl : ℕ} {Hl : Type} [Group Hl]
  {Tl : LiftedLetters Rd nl Hl} {actl : Hl → Rd.Perms → Rd.Perms}

/-- The action of the lifts on the sorts at readers equal to others. -/
theorem actsOnSorts_of_readers {readers readers' : Fin nl → ℕ}
    {hreaders : ∀ l a, Rd.readerCount (Tl.lo l a) = readers a}
    (hreaders' : ∀ l a, Rd.readerCount (Tl.lo l a) = readers' a) (h : Tl.ActsOnSorts readers hreaders actl) :
    Tl.ActsOnSorts readers' hreaders' actl := by
  obtain rfl : readers = readers' := funext fun a => (hreaders 1 a).symm.trans (hreaders' 1 a)
  exact h

end Readers

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The twist laws of the route. -/
local notation "𝔥𝔄" => routeTwist_laws X (routeTyping X)
set_option hygiene false in
/-- The twists of the letters of the route. -/
local notation "𝔥𝔗" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))
set_option hygiene false in
/-- The duals of the letter permutations of the route. -/
local notation "𝔪" => tablePerm_dual D DL DR C X.fixed X.finite
set_option hygiene false in
/-- The twist of the identity of the route. -/
local notation "𝔥𝔄₁" => (routeTwist_laws X (routeTyping X)).one
set_option hygiene false in
/-- The entries of the untyped core of the route in the range of the section. -/
local notation "𝔣₀" => routeDatum_rangeSection X (routeTyping X)
set_option hygiene false in
/-- The entries of the typed core of the route in the range of the section. -/
local notation "𝔣₁" => routeTD_rangeSection X (routeTyping X)

/-- **The lifts act on the sorts of the route at the readers of its untyped letters** (Lemmas 13.19 and 13.25): the
conjugations of the copies keep the sorts of the typed letters, read with the readers `routeReaders`. -/
theorem routeActsOnSortsR : (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀).ActsOnSorts (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 𝔞 := by
  have h := routeLifted_actsOnSorts (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
    (routeLabelledName X (routeTyping X)) (routeNames_pos X (routeTyping X)) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X (routeTyping X)) (routeLabelled_reader_algebraic X (routeTyping X))
    (routeLabelled_readerDual_algebraic X (routeTyping X))
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X (routeTyping X)).coupons
      (routeKeyData X (routeTyping X)).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X (routeTyping X)).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X (routeTyping X)).coupons
        (routeKeyData X (routeTyping X)).names c))
    (fun c => typedCouponTable (routeDatumAt X (routeTyping X)).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X (routeTyping X)).coupons
        (routeKeyData X (routeTyping X)).names c))
    (routeDatumAt X (routeTyping X)).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X)
  exact actsOnSorts_of_readers _ h

/-- The twists act trivially on the identity slot permutation. -/
theorem routeAct_one (t : Equiv.Perm (ClassVariant D DL DR C)) : 𝔞 t 1 = 1 := by
  apply slotPerm_injective (routeSort X)
  rw [slotPerm_copySlotConj, map_one]
  group

/-- **The support witness of the record of the text at the route from the walk of the route**
(Lemmas 12.4, 12.5 and 14.36): `RouteWitnessAt.of_routeSupport` with the twists, the letter permutations and the
lines of the route, the slot twist at the readers of the untyped letters, the twists of the readers, the typed
coupons and the Mal'tsev operation of the slot operation, for a walk of the route at Morita lines total on the old
letters. -/
theorem RouteWitnessAt.of_routeWalk (st : Input D → MacroState) (hq₀ : 0 < (routeTDatum X).slotWidth)
    (hrd : ∀ a, (routeTDatum X).readerCount a ≤ textLabelCount (routeTDatum X))
    (hrL : ∀ a, routeReaders X a ≤ textLabelCount (routeTDatum X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (routeTDatum X)} {Φ : Finset (routeTDatum X).sorts}
    {words : List GroupWordNode}
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth}
    {hop : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Φ) op}
    {couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)}
    {carries : Fin ((𝐂₀).datum 𝐟 𝐜).signature.coupons → Bool} {island : CExpr ((𝐂₀).datum 𝐟 𝐜).signature → Bool}
    (RW : Input D → RouteWalkAt 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X))
      𝔞 (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _)
      (textLabelCode (routeTDatum X)) hrd hrL M 𝔱𝔰 𝐗 Asel Φ words op hop couponOutL carries island)
    (harity : ∀ x, textBlockArity 𝐂 (routePerm X) 𝐂₀ (routeTD_laws X (routeTyping X)) (routeCodeLegs X) 𝐗
        (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 (st x) =
      ∑ j, LiftedLetters.textWidth (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (routeTD_laws X (routeTyping X)) (le_refl _)
        (RW x).e₀ (CExpr.selectOf 𝐗 (RW x).ws (RW x).hE) j)
    (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
    {r₀ : ℕ} [NeZero r₀]
    (hqr : (routeTDatum X).slotWidth ≤ r₀) (dfl : Fin r₀) {E A' : Type} (eE : BitEncoding E) (eA : BitEncoding A')
    (FI : RouteFoldInputs 𝐂 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X)) 𝐂₀ (routeTwist X (routeTyping X)) 𝔞
      (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (le_refl _) hrd hrL M 𝔱𝔰 𝐗 Asel
      Φ words op hop couponOutL carries island (EvenDatumCore.routeWordsC (routeCutsOf X)) 𝐞 st RW harity WL hsize 𝔥𝔄
      𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁ (routeWordTotalLines X M hML hcol hrow) (InputBits D) hqr dfl eE eA)
    (laws₀ : ((𝐂₀).datum 𝐟 𝐜).Laws)
    (hcount : ∀ x, 0 < (routeTDatum X).readerCount x)
    (hΦall : ∀ x, (routeTDatum X).letterSort x ∈ Φ) (hτΦ : ∀ t x, (𝔱𝔰 t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (couponLetters : ∀ ρ k g (tu : TSel (routeReaders X)), tu.letters = ((𝐂₀).datum 𝐟 𝐜).signature.input k →
      (couponOutL ρ k g tu).letters = ((𝐂₀).datum 𝐟 𝐜).signature.output k)
    {couponOutLM : Equiv.Perm (ClassVariant D DL DR C) → Fin (routeSignatureM 𝐂₀ 𝐟 𝐜).coupons →
      (routeTDatum X).Perms → TSel (routeReaders X) → TSel (routeReaders X)}
    (hco : ∀ ρ k g tu, couponOutLM ρ (((𝐂₀).datum 𝐟 𝐜).embedIdx k) g tu = couponOutL ρ k g tu)
    (φK : (routeLetters X).K.K →+* (routeLetters X).K.K)
    (hφ : ∀ x, (routeLetters X).K.complexEmbedding (φK x) = (routeLetters X).K.complexEmbedding x)
    (hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hexp : ∀ x, CExpr.expandVars 𝐗 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x)) (𝐞 (st x)) =
      CExpr.expandVars 𝐗 (RW x).ws (RW x).c)
    (RR : ∀ x, RouteRootAt (RW x)) :
    RouteWitnessAt X st :=
  RouteWitnessAt.of_routeSupport X st hq₀ hrd hrL RW harity WL hsize 𝔥𝔄 𝔥𝔗 𝔪 𝔥𝔄₁ 𝔣₀ 𝔣₁
    (routeWordTotalLines X M hML hcol hrow) hqr dfl eE eA FI laws₀ (routeReaders_pos X M) hcount (routeSlotTwistR X)
    hΦall hτΦ couponLetters (routeAct_one X)
    (routeTD_twistsReaders X (routeTyping X) (routePerm X) (routeReaders X)
      (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)))
    (routeActsOnSortsR X) hco φK hφ (routeTypedCouponsOf X (routeTyping X)) hop.malTsev hfam hexp RR

end Route

end SymPlGH.Record.Direct
