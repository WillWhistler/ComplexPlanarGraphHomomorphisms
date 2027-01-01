module

public import SymPlGH.Even.Direct.Route.RouteAnchoredAt
public import SymPlGH.Even.Direct.AnchoredCLMapAddr
public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge
public import SymPlGH.Even.Direct.MapAddrWords

/-!
# The compatibility on `Z_*` of the replay of the route at the walk tuple of the network at the lifts

Lemma 14.34 (the table vanishes outside the domain), Lemma 14.36, in the labelled frame of Lemma 14.24.

The turn tuple of an oracle reads it only at the word nodes, in their order, so it does not see the moved ports
(`oracleTurns_mapAddr`), and two oracles with the same selected words at the word nodes give the same tuple
(`oracleTurns_den_congr`). The compatibility with the strands at the lifts of the compiled replay of the route, over the
expansion of the route with the coupons carrying the strands, moves to the network at the lifts (its table nodes read
kept entries off COPY), to the carrying coupons pulled back from the typed datum (they agree at its occurrences) and to
the moved text (`strandCompatibleCL_routeLift`), and its tuple is the tuple of any oracle with the same selected words
at the word nodes of the moved text (`oracleTurns_mapAddr_den_congr`): the hypothesis `hcompatZ` of
`liveAgrees_route_liftX` from the compatibility of the replay (`compatZ_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Oracle

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ}
  {S : CouponSignature n} (A : SelAlg R) (O : ℕ → A.Sel)

/-- **The turn tuple of an oracle does not see the moved ports.** -/
theorem oracleTurns_mapAddr (f : ℕ × Bool → ℕ × Bool) :
    ∀ (c : CExpr S) (off : ℕ), oracleTurns hr A O (c.mapAddr f) off = oracleTurns hr A O c off
  | .comp g h, off => by
      simp only [CExpr.mapAddr, oracleTurns, nWord_mapAddr, oracleTurns_mapAddr f g, oracleTurns_mapAddr f h]
  | .tensor g h, off => by
      simp only [CExpr.mapAddr, oracleTurns, nWord_mapAddr, oracleTurns_mapAddr f g, oracleTurns_mapAddr f h]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .table _ _ _, _ => rfl

end Oracle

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
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => letterCupOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

variable {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
  (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  {inProgram outP inP' outP' : CExpr (routeRd X).signature → H}
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  {tabC tabC' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount}

/-- **The compatibility of a text of the route with the strands moves to the network at the lifts** (Lemma 14.34 in the
labelled frame of Lemma 14.24): over the expansion of the route with the coupons carrying the
strands, at a text whose table nodes read kept entries off COPY (`hkept`) and whose occurrences are coupons at which
the
two carrying tests agree (`hocc`), the compatibility at a tuple is the compatibility of the moved text over the network
at the lifts with the carrying coupons pulled back from the typed datum (`anchoredCL_congr_tables` and
`anchoredCL_congr_carries` in their compatibility form, `strandCompatibleCL_mapAddr`). -/
theorem strandCompatibleCL_routeLift
    {laws : ((routeTD X 𝐑).datum 𝐟 𝐜).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) → Matrix ((routeTD X 𝐑).datum 𝐟 𝐜).Reg ((routeTD X 𝐑).datum 𝐟 𝐜).Reg
      (routeLetters X).K.K}
    {M : MoritaLines ((routeTD X 𝐑).datum 𝐟 𝐜) laws} {states : Set MacroState}
    (DI : RouteIslandC (routeDatumAt X 𝐑) (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) laws B M
      (routeRail X) (routeTableSide X).table (routeTable X 𝐑) (routeTableSide X).NT states) (copyL : ℕ)
    {ws ws' : WordProgram} (g : ℕ × Bool → ℕ × Bool) (cR : CExpr (routeRd X).signature) (hc : cR.PortsMoved ws ws' g)
    (hkept : cR.TablesAll fun l s t => DI.Keep l (portWordAt ws s) (portWordAt ws t) ∧ l ≠ copyL)
    (hocc : cR.OccsAll fun k => 𝐩𝐜 k = routeCarry X k)
    (htabC : ∀ l s t, (CExpr.table (S := (routeRd X).signature) l s t).PortsMoved ws ws' g →
      tabC' l (g s) (g t) = tabC l s t)
    (htabF : ∀ l s t, (CExpr.table (S := (routeRd X).signature) l s t).PortsMoved ws ws' g →
      tabF' l (g s) (g t) = tabF l s t)
    (hin : ∀ c' : CExpr (routeRd X).signature, c'.PortsMoved ws ws' g → inP' (c'.mapAddr g) = inProgram c')
    (hout : ∀ c' : CExpr (routeRd X).signature, c'.PortsMoved ws ws' g → outP' (c'.mapAddr g) = outP c')
    (ρ : H) (y t : List (Fin d)) (σ : TSel (routeRd X).readerCount) :
    TL.StrandCompatibleCL hreaders code act inP' outP' (DI.liftX copyL) ws' 𝔠𝔲 couponOutL 𝐩𝐜 tabC' tabF' ρ
        (cR.mapAddr g) y t σ ↔
      TL.StrandCompatibleCL hreaders code act inProgram outP (routeEx X) ws 𝔠𝔲 couponOutL (routeCarry X) tabC tabF ρ cR y
        t σ := by
  have hT : cR.TablesAll fun l s t =>
      DI.liftTable copyL l (portWordAt ws s) (portWordAt ws t) =
        (routeTableSide X).table l (portWordAt ws s) (portWordAt ws t) :=
    tablesAll_imp (fun _ _ _ h => DI.liftTable_eq copyL h) _ hkept
  rw [strandCompatibleCL_mapAddr TL hreaders code act (DI.liftX copyL) 𝔠𝔲 couponOutL 𝐩𝐜 g htabC htabF hin hout cR hc,
    strandCompatibleCL_congr_carries TL hreaders code act inProgram outP (DI.liftX copyL) ws 𝔠𝔲 couponOutL (routeCarry X)
      𝐩𝐜 tabC tabF cR hocc]
  exact strandCompatibleCL_congr_tables TL hreaders code act inProgram outP (routeDatumAt X 𝐑).lo
    ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table
    (DI.liftTable copyL) ws couponOutL (routeCarry X) tabC tabF cR hT ρ y t σ

end Route

end SymPlGH.Record.Direct
