module

public import SymPlGH.Even.Direct.Route.RouteLiveWalkFam
public import SymPlGH.Even.Direct.Lifted.LiftedLiveZStar

/-!
# The live labellings of the walks of the route put their tuples in `Z_*` of the replay

Section 14 (the record vanishes off the domain `Z_*`), in the labelled frame of
Section 13.

A live labelling of the text of an entry of the route, consistent at the lift `1` and reading a tuple with a nonzero
record, reads a turn tuple compatible with the tuple at the moved text over the network at the lifts;
moved back, it is a compatible turn tuple of the replay of the respelled final state over the expansion of the route
(`zStar_routeReplay`).
The statement passes through the layers of the replay, the family, the walk and the family of inputs as the
compatibility of the walk tuple does (`zStar_routeFinal`, …, `zStar_routeWalkFam`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section ZStarAt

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

/-- **A live labelling of a moved text of a replay of the route puts its tuple in `Z_*` of the replay**
(Sections 13 and 14): a labelling consistent at the lift `1`, reading `y` with a nonzero
record, reads a turn tuple compatible with `y` at the moved text over the network at the lifts
(`zStarCL_of_liftRecord`), hence a compatible turn tuple of the replay over the expansion of the route
(`strandCompatibleCL_routeLift`, `strandCompatibleCL_congr_tab`). -/
theorem zStar_routeReplay
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    {states : Set MacroState}
    (DI : RouteIslandC (routeDatumAt X 𝐑) (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite)
      (routeTD_laws X 𝐑) (routeTwist X 𝐑) M (routeRail X) (routeTableSide X).table (routeTable X 𝐑)
      (routeTableSide X).NT states)
    (hleafL : ∀ l sh, routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.dl sh) →
      DI.leafL l = true)
    (hZs : ∀ Z ∈ DI.Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X 𝐑).oldLetters)
    (hpos : ∀ a, 0 < (𝐓).readerCount a)
    (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x))
    (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hA : TwistLaws (𝐓) (routeTwist X 𝐑) 𝔞)
    (hT : TwistsLetters (routeTwist X 𝐑) (𝐋) (routeTD_laws X 𝐑))
    (hR : TwistsReaders (routeTwist X 𝐑) (𝐋) (𝐓₀).readerCount 𝐡𝐫)
    (hact1 : ∀ t, 𝔞 t 1 = 1)
    (hcupT : ∀ w, readSlots (readCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (routeDatumAt X 𝐑).lo)).map
        (· + (1 + Expr.arity (wordCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w))))
    (hcapS : ∀ a, readSlots (𝔠𝔞 a) = [])
    {ws wsR : WordProgram}
    (g : ℕ × Bool → ℕ × Bool)
    (cR : CExpr (𝐓₀).signature)
    (hc : cR.PortsMoved wsR ws g)
    (hkept : cR.TablesAll fun l s t => DI.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ 𝐜𝐩)
    (hocc : cR.OccsAll fun k => 𝐩𝐜 k = routeCarry X k)
    (hanchR : (𝐋).AnchoredCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) wsR)
      (EvenProg.outPC 𝐋 (routeEx X) wsR) (DI.liftX 𝐜𝐩) wsR 𝔠𝔲
      (routeCouponOutL X I hpos un hun) 𝐩𝐜 (RouteLiftTabC X (routeEx X) wsR I hpos)
      (routeLiftTabF X (routeEx X) wsR I (routeCouponOutL X I hpos un hun)) (fun _ _ _ => []) 1 cR)
    (ho : CExpr.OccReadS 𝐩𝐜 (cR.mapAddr g))
    (hbl : CExpr.SumBlindC (DI.liftX 𝐜𝐩) ws 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) (cR.mapAddr g))
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) ws (cR.mapAddr g) = some (⟨[], [], e₀⟩, ps))
    (y : List (Fin d)) :
    ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) wsR 𝔠𝔲 cR ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) wsR)
        (EvenProg.outPC 𝐋 (routeEx X) wsR) (routeEx X) wsR 𝔠𝔲
        (routeCouponOutL X I hpos un hun) (routeCarry X) (RouteLiftTabC X (routeEx X) wsR I hpos)
        (routeLiftTabF X (routeEx X) wsR I (routeCouponOutL X I hpos un hun)) 1 cR y t' [] := by
  have hLI := liftedStrandInputs_routeAt X M DI hleafL hZs hpos un hun hunlo I hI (routeTD_couponFlowS X hpos) ws
    code hr hrT
  have hTA := routeTabsAgree X DI I hpos (routeCouponOutL X I hpos un hun) 𝐜𝐩 (d := d) g cR hc hkept
  have _ := hanchR
  have htabR : cR.TablesAll fun l s t => DI.liftTable 𝐜𝐩 l (portWordAt wsR s) (portWordAt wsR t) =
      (routeTableSide X).table l (portWordAt wsR s) (portWordAt wsR t) :=
    tablesAll_imp (fun _ _ _ h => DI.liftTable_eq 𝐜𝐩 h) cR hkept
  have hwc := wordCoords_turnCoords_congr_tables (routeDatumAt X 𝐑).lo
    ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table
    (DI.liftTable 𝐜𝐩) wsR cR htabR
  have hlen : nTurns (DI.liftX 𝐜𝐩) ws 𝔠𝔲 (cR.mapAddr g) = nTurns (routeEx X) wsR 𝔠𝔲 cR :=
    (nTurns_mapAddr (DI.liftX 𝐜𝐩) 𝔠𝔲 cR hc).trans (congrArg List.length hwc)
  have hin : ∀ c' : CExpr (𝐓₀).signature, c'.PortsMoved wsR ws g →
      EvenProg.inPC 𝐋 (DI.liftX 𝐜𝐩) ws (c'.mapAddr g) = EvenProg.inPC 𝐋 (routeEx X) wsR c' := by
    intro c' hc'
    rw [inPC_mapAddr (𝐋) (DI.liftX 𝐜𝐩) c' hc']
    unfold EvenProg.inPC
    rw [inLettersC_congr_letterOf (X := routeEx X) (X' := DI.liftX 𝐜𝐩) wsR rfl c']
  have hout : ∀ c' : CExpr (𝐓₀).signature, c'.PortsMoved wsR ws g →
      EvenProg.outPC 𝐋 (DI.liftX 𝐜𝐩) ws (c'.mapAddr g) = EvenProg.outPC 𝐋 (routeEx X) wsR c' := by
    intro c' hc'
    rw [outPC_mapAddr (𝐋) (DI.liftX 𝐜𝐩) c' hc']
    unfold EvenProg.outPC
    rw [outLettersC_congr_letterOf (X := routeEx X) (X' := DI.liftX 𝐜𝐩) wsR rfl c']
  -- the compatibility at the moved text over the network at the lifts is that of the replay over the route
  have hmove : ∀ t : List (Fin d),
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (DI.liftX 𝐜𝐩) ws) (EvenProg.outPC 𝐋 (DI.liftX 𝐜𝐩) ws)
          (DI.liftX 𝐜𝐩) ws 𝔠𝔲 (routeCouponOutL X I hpos un hun) 𝐩𝐜 (RouteLiftTabC X (DI.liftX 𝐜𝐩) ws I hpos)
          (routeLiftTabF X (DI.liftX 𝐜𝐩) ws I (routeCouponOutL X I hpos un hun)) 1 (cR.mapAddr g) y t [] ↔
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) wsR)
          (EvenProg.outPC 𝐋 (routeEx X) wsR) (routeEx X) wsR 𝔠𝔲
          (routeCouponOutL X I hpos un hun) (routeCarry X) (RouteLiftTabC X (routeEx X) wsR I hpos)
          (routeLiftTabF X (routeEx X) wsR I (routeCouponOutL X I hpos un hun)) 1 cR y t [] := by
    intro t
    rw [strandCompatibleCL_routeLift X (𝐋) 𝐡𝐫 code 𝔞 (routeCouponOutL X I hpos un hun) DI 𝐜𝐩 g cR hc hkept hocc
      (tabC := fun l s t => RouteLiftTabC X (DI.liftX 𝐜𝐩) ws I hpos l (g s) (g t))
      (tabF := fun l s t => routeLiftTabF X (DI.liftX 𝐜𝐩) ws I (routeCouponOutL X I hpos un hun) l (g s) (g t))
      (inProgram := EvenProg.inPC 𝐋 (routeEx X) wsR)
      (outP := EvenProg.outPC 𝐋 (routeEx X) wsR)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hin hout 1 y t []]
    exact (strandCompatibleCL_congr_tab (𝐋) 𝐡𝐫 code 𝔞 _ _ (routeEx X) wsR 𝔠𝔲 (routeCouponOutL X I hpos un hun)
      (routeCarry X) _ _ _ _ cR hTA 1 y t [])
  intro ℓ hcons hag hz
  have hE' : CExpr.expandVars (DI.liftX 𝐜𝐩) ws (cR.mapAddr g) = some (⟨[], [], e₀⟩, ps) :=
    (DI.expandVars_liftX_mapAddr 𝐜𝐩 g cR hc hkept).trans hE
  obtain ⟨t', htl, hct⟩ := LiftedLetters.zStarCL_of_liftRecord hLI hA hT hR hact1 (fun _ => rfl) (fun _ => rfl) hcupT
    hcapS (fun c _ _ hE'' => inPC_eq_wordPerm (𝐋) (DI.liftX 𝐜𝐩) ws c hE'')
    (fun c _ _ hE'' => outPC_eq_wordPerm (𝐋) (DI.liftX 𝐜𝐩) ws c hE'') ho hbl hE' 1 ℓ y hcons hag hz
  exact ⟨t', htl.trans hlen, (hmove t').mp hct⟩

end ZStarAt

section ZStarFinal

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => (routeDeco X (final x))
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => (respellState (final x))
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x)))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x)))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed
    shapes)
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X I hpos un hun)

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeFinal`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeFinal
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hlineOld : ∀ l (a : Fin (2 * (𝛋).names.length)), coreGood (routeTable X 𝐑) a → lineTest M ((𝐋).lo l a) = true)
    {ι : Type}
    (final : ι → MacroState)
    {decoder : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool}
    {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, RouteOwnerShapes (routeTable X 𝐑)
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) 𝐑 rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
    (x : ι)
    (hT : TerminalState (routeTable X 𝐑) (final x))
    (hpos : ∀ a, 0 < (𝐓).readerCount a)
    (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x))
    (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hA : TwistLaws (𝐓) (routeTwist X 𝐑) 𝔞)
    (hTw : TwistsLetters (routeTwist X 𝐑) (𝐋) (routeTD_laws X 𝐑))
    (hR : TwistsReaders (routeTwist X 𝐑) (𝐋) (𝐓₀).readerCount 𝐡𝐫)
    (hact1 : ∀ t, 𝔞 t 1 = 1)
    (hcupT : ∀ w, readSlots (readCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (routeDatumAt X 𝐑).lo)).map
        (· + (1 + Expr.arity (wordCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w))))
    (hcapS : ∀ a, readSlots (𝔠𝔞 a) = [])
    (couponLettersL : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) k (g : (𝐓).Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (𝐨𝐋 ρ k g tu).letters = (routeRd X).signature.output k)
    {ws : WordProgram}
    (g : ℕ × Bool → ℕ × Bool)
    (hc : (𝐫𝐑).PortsMoved 𝐰𝐑 ws g)
    (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
    (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    {K : Type}
    [Field K]
    [StarRing K]
    (Tab : ReplayTable K)
    (listOne : ℕ → Bool)
    (tsrcA : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (well : (𝐏).1.WellFormed)
    (opp : (𝐏).1.OppositeEnds)
    (hprog : ∀ e ∈ (𝐏).1.ribbonNames, (𝐃).addrOf 𝐏 e < ((𝐃).progOf 𝐏).length ∧
      (eraseDecorated ((𝐃).progOf 𝐏)).word ((𝐃).addrOf 𝐏 e) = macroWord (𝐏).1 e)
    (capN : CapsRead (routeEx X) 𝐰𝐑 𝔠𝔲 ((𝐃).addrOf 𝐏) ((𝐏).1.2.2.flatMap (·.2)))
    (hLC : LabelComponents Tab listOne tsrcA 𝐏)
    (hold : ∀ y ∈ drawingPositions (𝐏).1, OldPlace Tab 𝐏 y)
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
    (ho : CExpr.OccReadS 𝐩𝐜 ((𝐫𝐑).mapAddr g))
    (hbl : CExpr.SumBlindC ((𝐃𝐈).liftX 𝐜𝐩) ws 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) ((𝐫𝐑).mapAddr g))
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) ws ((𝐫𝐑).mapAddr g) = some (⟨[], [], e₀⟩, ps))
    (y : List (Fin d)) :
    ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y t' [] := by
  have hkept := routeReplay_kept X (routeTwist_laws X 𝐑).one M hlineOld final hwf typed shapes x hT
  have hanchR := anchoredCL_routeLift X (𝐋) 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑)
    (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑) 𝐨𝐋 (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋)
    tabOrig tabSteps Tab listOne tsrcA 𝐃 𝐏 𝐃𝐈 𝐜𝐩 couponLettersL hact1 well opp hprog capN hLC hold hlab hrows
    intlSides hint1 hint2 hv hkept (fun _ _ _ => []) 1
  exact zStar_routeReplay
    X M 𝐃𝐈 (fun _ _ h => route_core_leaf_l X h) (routeOldLeafWords_old X) hpos un hun hunlo I hI code hr hrT hA hTw hR
    hact1 hcupT hcapS g 𝐫𝐑 hc hkept (routeCompressReplayC_occsAll_carries X 𝐃 𝐏) hanchR ho hbl hE y

end ZStarFinal

section ZStarFam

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => (routeDeco X (final x))
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => (respellState (final x))
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x)))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x)))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed
    shapes)
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X I hpos un hun)
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => (eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts)))
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1
  (phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
    (routeRecipeDatum X (final x)).cuts))

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeFam`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeFam
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hlineOld : ∀ l (a : Fin (2 * (𝛋).names.length)), coreGood (routeTable X 𝐑) a → lineTest M ((𝐋).lo l a) = true)
    {ι : Type}
    (final : ι → MacroState)
    {decoder : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool}
    {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, RouteOwnerShapes (routeTable X 𝐑)
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) 𝐑 rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
    (x : ι)
    (hT : TerminalState (routeTable X 𝐑) (final x))
    (hpos : ∀ a, 0 < (𝐓).readerCount a)
    (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x))
    (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hA : TwistLaws (𝐓) (routeTwist X 𝐑) 𝔞)
    (hTw : TwistsLetters (routeTwist X 𝐑) (𝐋) (routeTD_laws X 𝐑))
    (hR : TwistsReaders (routeTwist X 𝐑) (𝐋) (𝐓₀).readerCount 𝐡𝐫)
    (hact1 : ∀ t, 𝔞 t 1 = 1)
    (hcupT : ∀ w, readSlots (readCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (routeDatumAt X 𝐑).lo)).map
        (· + (1 + Expr.arity (wordCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w))))
    (hcapS : ∀ a, readSlots (𝔠𝔞 a) = [])
    (couponLettersL : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) k (g : (𝐓).Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (𝐨𝐋 ρ k g tu).letters = (routeRd X).signature.output k)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a)
    (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x))
    (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x))
    {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
    (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    {K : Type}
    [Field K]
    [StarRing K]
    (Tab : ReplayTable K)
    (listOne : ℕ → Bool)
    (tsrcA : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (well : (𝐏).1.WellFormed)
    (opp : (𝐏).1.OppositeEnds)
    (hprog : ∀ e ∈ (𝐏).1.ribbonNames, (𝐃).addrOf 𝐏 e < ((𝐃).progOf 𝐏).length ∧
      (eraseDecorated ((𝐃).progOf 𝐏)).word ((𝐃).addrOf 𝐏 e) = macroWord (𝐏).1 e)
    (capN : CapsRead (routeEx X) 𝐰𝐑 𝔠𝔲 ((𝐃).addrOf 𝐏) ((𝐏).1.2.2.flatMap (·.2)))
    (hLC : LabelComponents Tab listOne tsrcA 𝐏)
    (hold : ∀ y ∈ drawingPositions (𝐏).1, OldPlace Tab 𝐏 y)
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
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    (y : List (Fin d)) :
    ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y t' [] := by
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
  rw [hcf] at ho hbl hE
  exact zStar_routeFinal
    X M hlineOld final hwf typed shapes x hT hpos un hun hunlo I hI code hr hrT hA hTw hR hact1 hcupT hcapS
    couponLettersL _ hc tabOrig tabSteps Tab listOne tsrcA well opp hprog capN hLC hold hlab hrows intlSides hint1
    hint2 hv ho hbl hE y

end ZStarFam

section ZStarFamR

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => (routeDeco X (final x))
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => (respellState (final x))
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x)))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x)))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed
    shapes)
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X I hpos un hun)
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => (eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts)))
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1
  (phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
    (routeRecipeDatum X (final x)).cuts))

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeFamR`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeFamR
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hlineOld : ∀ l (a : Fin (2 * (𝛋).names.length)), coreGood (routeTable X 𝐑) a → lineTest M ((𝐋).lo l a) = true)
    {ι : Type}
    (final : ι → MacroState)
    {decoder : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool}
    {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, RouteOwnerShapes (routeTable X 𝐑)
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) 𝐑 rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
    (x : ι)
    (hT : TerminalState (routeTable X 𝐑) (final x))
    (hpos : ∀ a, 0 < (𝐓).readerCount a)
    (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x))
    (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hA : TwistLaws (𝐓) (routeTwist X 𝐑) 𝔞)
    (hTw : TwistsLetters (routeTwist X 𝐑) (𝐋) (routeTD_laws X 𝐑))
    (hR : TwistsReaders (routeTwist X 𝐑) (𝐋) (𝐓₀).readerCount 𝐡𝐫)
    (hact1 : ∀ t, 𝔞 t 1 = 1)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a)
    (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x))
    (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x))
    {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hshapes : routeShapes X (final x))
    (hcups : CupsOffAt (routeRail X) (final x))
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (final x))
    (hports : PortsJunctionShapes (final x))
    (hty : (final x).1.OwnersTyped)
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
    (hrl : ∀ a, (routeTableSide X).NT.readLetter a = (routeEx X).letterOf a)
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
    (ho : CExpr.OccReadS 𝐩𝐜 𝐜𝐅)
    (hbl : CExpr.SumBlindC ((𝐃𝐈).liftX 𝐜𝐩) 𝐰𝐬 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) 𝐜𝐅)
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    (y : List (Fin d)) :
    ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y t' [] := by
  have hF := routeReplay_drawingFacts X hT hprobes (typed x) hlabels hLCr
  refine zStar_routeFam
    X M hlineOld final hwf typed shapes x hT hpos un hun hunlo I hI code hr hrT hA hTw hR hact1
    (fun w => readSlots_readCup (R := 𝐓₀) (routeDatumAt X 𝐑).lo 𝔠𝔲
      (forced_letterCupOf (R := 𝐓₀) ((routeDatumAt X 𝐑).datum_laws (routeDatum_rangeSection X 𝐑)
        (routeLetters X).conj_emb) (routeDatumAt X 𝐑).lo ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜))) w)
    (fun a => readSlots_letterCapOf (R := 𝐓₀) (routeDatumAt X 𝐑).lo
      ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a)
    (fun ρ k g tu htu => letters_couponOutLOf 𝐋 (𝐓₀).readerCount 𝐡𝐫 un hun I
      (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) hunlo (typedCouponOut_letters (routeTD X 𝐑) 𝐟 𝐜 hpos) ρ k g tu htu)
    hpos₀ hprobes hlabels hLCr hS Sh
    (routeTabOrig (routeTable X 𝐑).transportLabel (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) 𝐰𝐑)
    (routeTabSteps (routeTable X 𝐑).transportLabel (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) 𝐰𝐑)
    (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 hF.1 hF.2.1 hF.2.2.1
    (CutGraph.capsRead_route X hT hprobes ((routeDatumAt X 𝐑).datum_laws (routeDatum_rangeSection X 𝐑)
      (routeLetters X).conj_emb) _)
    hF.2.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.1 (hF.2.2.2.2.2.2 _) (fun _ => []) (by simp)
    (List.pairwise_of_forall fun _ _ _ hs => absurd hs List.not_mem_nil)
    (fun v hv => Or.inl (routeNodes_hv X 𝔠𝔲 (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos (d := d))
      (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋 (d := d)) (routeTable X 𝐑) (routeTable X 𝐑) hT hprobes (typed x) hlabels
      hLCr hshapes hcups hdead hports hty htables hrl hcapR hoffOcc hTin v hv))
    ho hbl hE y

end ZStarFamR

section ZStarWalk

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => (routeDeco X (final x))
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => (respellState (final x))
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x)))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x)))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed
    shapes)
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X I hpos un hun)
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => (eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts)))
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1
  (phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
    (routeRecipeDatum X (final x)).cuts))

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeWalkAt`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeWalkAt
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type}
    (final : ι → MacroState)
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, routeShapes X (final x))
    (x : ι)
    (hT : TerminalState (routeTable X 𝐑) (final x))
    (hpos : ∀ a, 0 < (𝐓).readerCount a)
    (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x))
    (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a)
    (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x))
    (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x))
    {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hcups : CupsOffAt (routeRail X) (final x))
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (final x))
    (hports : PortsJunctionShapes (final x))
    (hty : (final x).1.OwnersTyped)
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
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    (Dom : List (Fin d) → Prop) :
    ∀ y, Dom y → ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 I hpos) (routeLiftTabF X (routeEx X) 𝐰𝐑 I 𝐨𝐋) 1 𝐫𝐑 y t' [] := fun y hy =>
  zStar_routeFamR
    X M (fun l a ha => routeTD_lineTest_old M hML _ l a ha) final hwf typed shapes x hT hpos un hun hunlo I hI code hr
    hrT (routeTwist_laws X 𝐑)
    (routeTD_twistsLetters X 𝐑 (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)
      (routeTD_laws X 𝐑))
    (routeTD_twistsReaders X 𝐑 (routePerm X) _ 𝐡𝐫) (routeAct_one X) hpos₀ hprobes hlabels hLCr hS Sh (shapes x) hcups
    hdead hports hty htables (fun _ => rfl) hcapR hoffOcc hTin (routeExpr_occReadS X 𝐩𝐜 (final x) hpos₀ _)
    (routeExpr_sumBlindC X M (fun l a ha => routeTD_lineTest_old M hML _ l a ha) final hwf typed shapes x hT
      hpos₀ hprobes hlabels hLCr hS Sh (shapes x))
    hE y

end ZStarWalk

section ZStarWalkR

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => (routeDeco X (final x))
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => (respellState (final x))
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x)))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x)))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed
    shapes)
set_option hygiene false in
/-- The typed letters of the route have readers. -/
local notation "𝐡𝐩" => (routeWalk_readerPos X M)
set_option hygiene false in
/-- The coupon image of the route. -/
local notation "𝐈" => (routeWalkImage X)
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X 𝐈 𝐡𝐩 (routeUntyped X (routeTyping X)) (routeWalk_hun X))
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => (eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts)))
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1
  (phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
    (routeRecipeDatum X (final x)).cuts))

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeWalkR`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeWalkR
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type}
    (final : ι → MacroState)
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, routeShapes X (final x))
    (x : ι)
    (hT : TerminalState (routeTable X 𝐑) (final x))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a)
    (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x))
    (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x))
    {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (final x))
    (hports : PortsJunctionShapes (final x))
    (hty : (final x).1.OwnersTyped)
    (htables : ∀ v ∈ (𝐏).1.2.2, ∀ r, v.1 = .inr r →
      LiftedLetters.TablesOKL (routeEx X) ((𝐃).words (𝐏)) 𝔠𝔲
          (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩 (d := d))
          (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋 (d := d))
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
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    (Dom : List (Fin d) → Prop) :
    ∀ y, Dom y → ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩) (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋) 1 𝐫𝐑
        y t' [] := fun y hy =>
  zStar_routeWalkAt
    X M hML final hwf typed shapes x hT 𝐡𝐩 (routeUntyped X 𝐑) (routeWalk_hun X) (routeUntyped_lo X 𝐑 𝐟 𝐜 _) 𝐈 rfl code
    hr hrT hpos₀ hprobes hlabels hLCr hS Sh (routeCupsOff_terminal X hT hty (shapes x)) hdead hports hty htables hcapR
    hoffOcc hTin hE Dom y hy

end ZStarWalkR

section ZStarWalkT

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => (routeDeco X (final x))
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => (respellState (final x))
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x)))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x)))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed
    shapes)
set_option hygiene false in
/-- The typed letters of the route have readers. -/
local notation "𝐡𝐩" => (routeWalk_readerPos X M)
set_option hygiene false in
/-- The coupon image of the route. -/
local notation "𝐈" => (routeWalkImage X)
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X 𝐈 𝐡𝐩 (routeUntyped X (routeTyping X)) (routeWalk_hun X))
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => (eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts)))
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1
  (phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
    (routeRecipeDatum X (final x)).cuts))

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeWalkT`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeWalkT
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type}
    (final : ι → MacroState)
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, routeShapes X (final x))
    (x : ι)
    (hT : TerminalState (routeTable X 𝐑) (final x))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a)
    (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x))
    (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x))
    {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (final x))
    (hports : PortsJunctionShapes (final x))
    (hty : (final x).1.OwnersTyped)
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
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    (Dom : List (Fin d) → Prop) :
    ∀ y, Dom y → ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩) (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋) 1 𝐫𝐑
        y t' [] := fun y hy =>
  zStar_routeWalkR
    X M hML final hwf typed shapes x hT code hr hrT hpos₀ hprobes hlabels hLCr hS Sh hdead hports hty
    (routeOwner_tablesOKL X hT hprobes (typed x) M 𝔠𝔲) hcapR hoffOcc hTin hE Dom y hy

end ZStarWalkT

section ZStarWalkH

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The decorated replay of the final state. -/
local notation "𝐃" => (routeDeco X (final x))
set_option hygiene false in
/-- The respelled final state. -/
local notation "𝐏" => (respellState (final x))
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => (compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x)))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x)))
set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => (routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed
    shapes)
set_option hygiene false in
/-- The typed letters of the route have readers. -/
local notation "𝐡𝐩" => (routeWalk_readerPos X M)
set_option hygiene false in
/-- The coupon image of the route. -/
local notation "𝐈" => (routeWalkImage X)
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X 𝐈 𝐡𝐩 (routeUntyped X (routeTyping X)) (routeWalk_hun X))
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => (eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts)))
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1
  (phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) (slpChains (respellState (final x)) S)
    (routeRecipeDatum X (final x)).cuts))

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeWalkH`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeWalkH
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type}
    (final : ι → MacroState)
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, routeShapes X (final x))
    (x : ι)
    (hT : TerminalState (routeTable X 𝐑) (final x))
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a)
    (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x))
    (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x))
    {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X))
    (hdead : DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (final x))
    (hports : PortsJunctionShapes (final x))
    (hty : (final x).1.OwnersTyped)
    {e₀ : OExpr (𝐓₀).signature [] []}
    {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) 𝐰𝐬 𝐜𝐅 = some (⟨[], [], e₀⟩, ps))
    (Dom : List (Fin d) → Prop) :
    ∀ y, Dom y → ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) 𝐰𝐑 𝔠𝔲 𝐫𝐑 ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) 𝐰𝐑) (EvenProg.outPC 𝐋 (routeEx X) 𝐰𝐑)
        (routeEx X) 𝐰𝐑 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) 𝐰𝐑 𝐈 𝐡𝐩) (routeLiftTabF X (routeEx X) 𝐰𝐑 𝐈 𝐨𝐋) 1 𝐫𝐑
        y t' [] := fun y hy =>
  zStar_routeWalkT
    X M hML final hwf typed shapes x hT code hr hrT hpos₀ hprobes hlabels hLCr hS Sh hdead hports hty
    (fun _ _ r _ => recipeCapsRead_of_wordCapAt _ _ (routeRail X) (routeEx X)
      ((routeDatumAt X 𝐑).datum_laws (routeDatum_rangeSection X 𝐑) (routeLetters X).conj_emb) 𝔠𝔲 (fun _ => rfl)
      (fun a => forced_letterCapOf (R := 𝐓₀)
        (laws := (routeDatumAt X 𝐑).datum_laws (routeDatum_rangeSection X 𝐑) (routeLetters X).conj_emb)
        (lo := (routeDatumAt X 𝐑).lo) (hdual := (routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) r)
    (routeOccTarget_offRail X hT hprobes (typed x) hlabels (shapes x))
    (routeInputUnitG X (routeRd X).Perms hT hprobes (typed x) hlabels hLCr) hE Dom y hy

end ZStarWalkH

section ZStarWalkFam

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
local notation "𝐑" => (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => (rangeSection (routeLetters X).K)
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => (starRingEnd (routeLetters X).K.K)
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
local notation "𝐋" => (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The readers of the lifted letters of the route. -/
local notation "𝐡𝐫" => (routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite))
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => (pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The carrying coupons of the typed datum of the route. -/
local notation "𝐭𝐜" => (typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
set_option hygiene false in
/-- The twist action of the route. -/
local notation "𝔞" => (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X)))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => (letterCupOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))

set_option hygiene false in
/-- The genuine caps of the letters of the untyped datum. -/
local notation "𝔠𝔞" => (letterCapOf (R := (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => (routeKeyData X (routeTyping X))
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy

set_option hygiene false in
/-- The coupon image of the route. -/
local notation "𝐈" => (routeWalkImage X)
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => (letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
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
local notation "𝐏𝐟" ξ:max => (compactProg (𝐂𝐑𝐁 ξ) (compactDecoW (respellState (p ξ))
  (slpChains (respellState (p ξ)) (S ξ)) (routeRecipeDatum X (p ξ)).cuts))
set_option hygiene false in
/-- The expression of the walk at an input. -/
local notation "𝐜𝐟" ξ:max => (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)) hpos (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (p ξ))).1
  (phiTableW (fun _ => routeRecipeDatum X (p ξ)) (respellState (p ξ)) (slpChains (respellState (p ξ)) (S ξ))
    (routeRecipeDatum X (p ξ)).cuts))
set_option hygiene false in
/-- The word coordinates of the walk at an input. -/
local notation "𝐰𝐩𝐟" ξ:max => (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (𝐏𝐟 ξ)))
set_option hygiene false in
/-- The selection algebra of the walk at an input and a tuple. -/
local notation "𝐀𝐰" ξ:max Y:max => (decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl (𝐏𝐟 ξ))
  (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X)) (routeTwist X (routeTyping X)) 𝔞
    (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) loT un hcount (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ) (mkf ξ) (Wsf ξ) (D₀f ξ) Y))
set_option hygiene false in
/-- The oracle of the walk at an input and a tuple. -/
local notation "𝐎𝐰" ξ:max Y:max => (rwOr (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) hreaders₀ (routeSlotTwistR X) (𝐏𝐟 ξ) (𝐜𝐟 ξ)
  (Tmf ξ)
  (Wof ξ) (𝐰𝐩𝐟 ξ) Y)
set_option hygiene false in
/-- The replay of the respelled final state at an input. -/
local notation "𝐫𝐑" ξ:max => (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (routeDeco X (p ξ)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (p ξ))) (respellState (p ξ)))
set_option hygiene false in
/-- The words of the replay of the respelled final state at an input. -/
local notation "𝐰𝐑" ξ:max => (compressWords (routeDeco X (p ξ)).progOf (routeDeco X (p ξ)).addrOf (respellState (p ξ)))
set_option hygiene false in
/-- The coupon outputs at the lifts. -/
local notation "𝐨𝐋" => (routeCouponOutL X (routeWalkImage X) (routeWalk_readerPos X M) (routeUntyped X (routeTyping X))
  (routeWalk_hun X))

/-- **A live labelling puts its tuple in `Z_*` of the replay of the route** (Sections 13 and 14): as
`liveAgrees_routeWalkFam`, with the compatible turn tuple of the replay in place of the walk tuple. -/
theorem zStar_routeWalkFam
    (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    {ι : Type}
    (p : ι → MacroState)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : ι → TablePieces 𝐋𝐎 𝐓𝐒)
    (ss : ι → List CEnd)
    (rd : ι → ℕ → ℕ → List (ℕ × ℕ))
    (S : ι → KeySLP)
    (hwf : ∀ x, ∀ v ∈ (p x).1.2.2, ∀ r, v.1 = .inr r → r.Within (p x).1.1.length)
    (typed : ∀ x, (p x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, routeShapes X (p x))
    (hT : ∀ x, TerminalState (routeTable X 𝐑) (p x))
    (hprobes : ∀ x, ∀ q ∈ (p x).probes, q.Within (p x).1.1.length)
    (hlabels : ∀ x, OwnerLabels 𝐋𝐎 𝐓𝐒 (p x))
    (hLCr : ∀ x, LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (p x))
    (hS : ∀ x, KeySLPOK (respellState (p x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (p x))) (S x))
    (hdead : ∀ x, DeadShapes (routeTableSide X).NT.listOne (routeLetterSrc X) (routeRail X)
      (routeTable X (routeTyping X)).transportLabel (p x))
    (hports : ∀ x, PortsJunctionShapes (p x))
    (hty : ∀ x, (p x).1.OwnersTyped)
    {d : ℕ}
    (code : (𝐓).Perms ↪ Fin d)
    (hr : ∀ a, (𝐓₀).readerCount a ≤ d)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (e₀f : ι → OExpr (𝐓₀).signature [] [])
    (psf : ι → List ℕ)
    (hEf : ∀ ξ, CExpr.expandVars (routeEx X) (eraseDecorated (𝐏𝐟 ξ)) (𝐜𝐟 ξ) = some (⟨[], [], e₀f ξ⟩, psf ξ))
    (Dom : ι → List (Fin d) → Prop) :
    ∀ ξ Y, Dom ξ Y → ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount (e₀f ξ),
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 (e₀f ξ) ℓ →
      Agrees code hr (e₀f ξ) ℓ (psf ξ) Y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) (e₀f ξ) ℓ ≠ 0 →
      ∃ t' : List (Fin d), t'.length = nTurns (routeEx X) (𝐰𝐑 ξ) 𝔠𝔲 (𝐫𝐑 ξ) ∧
        (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) (𝐰𝐑 ξ)) (EvenProg.outPC 𝐋 (routeEx X) (𝐰𝐑 ξ))
        (routeEx X) (𝐰𝐑 ξ) 𝔠𝔲 𝐨𝐋 (routeCarry X)
        (RouteLiftTabC X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) (routeWalk_readerPos X M))
        (routeLiftTabF X (routeEx X) (𝐰𝐑 ξ) (routeWalkImage X) 𝐨𝐋) 1 (𝐫𝐑 ξ) Y t' [] := fun ξ Y hY =>
  zStar_routeWalkH
    X M hML p hwf typed shapes ξ (hT ξ) code hr hrT hpos (hprobes ξ) (hlabels ξ) (hLCr ξ) (hS ξ) (𝐂𝐑𝐁 ξ) (hdead ξ)
    (hports ξ) (hty ξ) (hEf ξ) (Dom ξ) Y hY

end ZStarWalkFam

end SymPlGH.Record.Direct
