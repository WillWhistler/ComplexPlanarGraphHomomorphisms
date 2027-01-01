module

public import SymPlGH.Even.Direct.Route.RouteLiftedInputsAt
public import SymPlGH.Even.Direct.Route.RouteMirrorLabelsFull

/-!
# The labels of the word nodes of the expansion of the route at its data of the island cores

Lemmas 14.23, 14.34 and 14.37, read in the labelled frame of
Lemma 14.24.

At the typed datum of the route over its untyped datum, with the permutations of the variants by the letters of the
table and the twist of the copy reorders, every word node of the expansion of the route over the table of its table
side has its labels fixed by its reader slots at the lifts (`routeIslandC_slotsFixL`): `slotsFixL_wordNodes_route` at
the typed coupons of the route (`routeTypedCoupon_cup_lo`, `routeTypedCoupon_cap_lo`), the typed rails
(`routeRailT_typed`), the forced typed cups and caps and the untwisted read cups and caps of the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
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
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The typed coupons of the route. -/
local notation "𝐡" => routeTypedCouponsOf X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)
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

/-- **Every word node of the expansion of the route over the table of its table side has its labels fixed by its
reader slots at the lifts** (Lemma 14.34 at the lifts, Lemma 14.24): `slotsFixL_wordNodes_route` at the data `DI`
of the island cores of the table side of the route and a coupon image `I` reading the typed coupons of the route. -/
theorem routeIslandC_slotsFixL
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑)) {states : Set MacroState}
    (DI : RouteIslandC (routeDatumAt X 𝐑) (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite)
      (routeTD_laws X 𝐑) (routeTwist X 𝐑) M (routeRail X) (routeTableSide X).table (routeTable X 𝐑)
      (routeTableSide X).NT states)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) 𝐡)
    (ws : WordProgram) {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d) :
    ∀ c : CExpr (𝐓₀).signature, IsWordNode c → ∀ {E : Σ u v, OExpr (𝐓₀).signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt (routeDatumAt X 𝐑).lo
        ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table) ws c =
          some (E, ps) →
        (𝐋).SlotsFixL (routeTD_laws X 𝐑) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑)
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          (𝐓₀).readerCount code hr E.2.2 := by
  have hfT := routeTD_rangeSection X 𝐑
  have mate := tablePerm_dual D DL DR C X.fixed X.finite
  exact DI.slotsFixL_wordNodes_route I (routeTableSide_untwisted X) (routeTwist_laws X 𝐑).one
    (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
    (fun g => copySlotConj_one _ _ g) (routeTD_readerCount_lifted X 𝐑 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite))
    (tl := routeTypedLetter 𝛋.names (tablePerm D DL DR C X.fixed X.finite))
    (fun x l => lo_routeTypedLetter (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) x l)
    (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate)
    (routeTypedLetter_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate)
    (fun ρ a => by rw [hI]; exact routeTypedCoupon_cup_lo 𝐡 mate ρ a)
    (fun ρ a => by rw [hI]; exact routeTypedCoupon_cap_lo 𝐡 mate ρ a)
    (routeRailT_typed X)
    (fun a => by
      unfold letterCupOf
      rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
      exact SymPlGH.Record.Direct.naturalCoupon_datumCup _ _)
    (fun a => by
      unfold letterCapOf
      rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
      exact SymPlGH.Record.Direct.naturalCoupon_datumCap _ _)
    (untwisted_readCup (R := 𝐓₀) (𝐋).σ (routeDatumAt X 𝐑).lo _
      (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate))
    (fun w => by
      unfold wordCapAt
      split
      · exact untwisted_wordCap (𝐋).σ (routeDatumAt X 𝐑).lo _
          (untwisted_letterCapOf (R := 𝐓₀) (𝐋).σ (routeDatumAt X 𝐑).lo _
            (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate)) w
      · exact untwisted_readCap (R := 𝐓₀) (𝐋).σ (routeDatumAt X 𝐑).lo _
          (routeLifted_σ_lo_dual (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X 𝐑) mate) w)
    ws code hr hrT

end Route

end SymPlGH.Record.Direct
