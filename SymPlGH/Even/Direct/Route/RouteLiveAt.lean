module

public import SymPlGH.Even.Direct.Route.RouteLiveText
public import SymPlGH.Even.Direct.Route.RouteLiftedInputsAt
public import SymPlGH.Even.Direct.Route.RouteCouponFlow
public import SymPlGH.Even.Direct.Route.RouteCompatLift
public import SymPlGH.Even.Direct.Route.RouteAnchoredTabs

/-!
# The live labellings of the walk of the route read the walk tuple

Sections 12 and 14, in the labelled frame of
Section 13: the hypothesis `hlive` of the root of the walk of the route at a moved text of
the compiled replay (`liveAgrees_routeReplay`).

The network of the strands at the lifts reads the kept entries of the island cores off COPY of any data `DI` of the
island cores of the route. At the compiled replay `cR` of a state of the route, moved to the text of the walk by a map
of the ports `g`:

* the node facts of the strands at the lifts are those at the datum of the route (`liftedStrandInputs_routeAt`), the
  coupons of the typed datum carrying the positions off the summed letters (`routeTD_couponFlowS`);
* the replay is anchored over the network at the lifts (`anchoredCL_routeLift`), the table clauses and outputs of the
  network at the moved ports agreeing at the table nodes of the replay with those over the expansion of the route
  (`routeTabsAgree`, `anchoredCL_congr_tab`);
* a tuple of `Z_*` of the moved text has a compatible turn tuple over the expansion of the route at the replay
  (`strandCompatibleCL_routeLift`), so the replay reads the replay tuple (`hcompatR`, the compatibility of the replay
  `compatZ_route`), which is the walk tuple when the replay tuple is compatible (`hden`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X X' : CompressedExpansion R.signature}
  (ws : WordProgram)

/-- **The letters at the input of an expression read only the letter map of the expansion.** -/
theorem inLettersC_congr_letterOf (h : X'.letterOf = X.letterOf) :
    ∀ c : CExpr R.signature, inLettersC X' ws c = inLettersC X ws c
  | .comp f _ => inLettersC_congr_letterOf h f
  | .tensor f g => by simp only [inLettersC, inLettersC_congr_letterOf h f, inLettersC_congr_letterOf h g]
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .identity _ => by simp only [inLettersC, h]
  | .cup _ => rfl
  | .cap _ => by simp only [inLettersC, h]
  | .table _ _ _ => by simp only [inLettersC, h]

/-- **The letters at the output of an expression read only the letter map of the expansion.** -/
theorem outLettersC_congr_letterOf (h : X'.letterOf = X.letterOf) :
    ∀ c : CExpr R.signature, outLettersC X' ws c = outLettersC X ws c
  | .comp _ g => outLettersC_congr_letterOf h g
  | .tensor f g => by simp only [outLettersC, outLettersC_congr_letterOf h f, outLettersC_congr_letterOf h g]
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .identity _ => by simp only [outLettersC, h]
  | .cup _ => by simp only [outLettersC, h]
  | .cap _ => rfl
  | .table _ _ _ => by simp only [outLettersC, h]

end Letters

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

/-- **The table clause at the lifts of the route** over an expansion at a word program. -/
abbrev RouteLiftTabC (Xe : CompressedExpansion (𝐓₀).signature) (ws : WordProgram)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜)) (hpos : ∀ a, 0 < (𝐓).readerCount a) {d : ℕ} :
    ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) → TSel (𝐓₀).readerCount →
      Prop :=
  (𝐋).liftTabC I (routeTD_laws X 𝐑) 𝐡𝐫 Xe ws (fun _ => false) (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) 𝐭𝐜

/-- **The table output at the lifts of the route** over an expansion at a word program. -/
abbrev routeLiftTabF (Xe : CompressedExpansion (𝐓₀).signature) (ws : WordProgram)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (𝐓₀).signature.coupons → (𝐓).Perms →
      TSel (𝐓₀).readerCount → TSel (𝐓₀).readerCount) {d : ℕ} :
    ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) → TSel (𝐓₀).readerCount →
      TSel (𝐓₀).readerCount :=
  (𝐋).liftTabF I (routeTD_laws X 𝐑) 𝐡𝐫 Xe ws couponOutL

variable {M : MoritaLines (𝐓) (routeTD_laws X 𝐑)} {states : Set MacroState}
  (DI : RouteIslandC (routeDatumAt X 𝐑) (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite)
    (routeTD_laws X 𝐑) (routeTwist X 𝐑) M (routeRail X) (routeTableSide X).table (routeTable X 𝐑)
    (routeTableSide X).NT states)
  (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜)) (hpos : ∀ a, 0 < (𝐓).readerCount a)
  (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (𝐓₀).signature.coupons → (𝐓).Perms →
    TSel (𝐓₀).readerCount → TSel (𝐓₀).readerCount)

/-- **The table clauses and outputs of the network at the lifts at moved ports agree with those over the expansion of
the route at the table nodes of a text reading kept entries off COPY** (Sections 13 and 14): a table clause and
output read only the words of the ports and the entry there, which is the same entry. -/
theorem routeTabsAgree (copyL : ℕ) {d : ℕ} {ws wsR : WordProgram} (g : ℕ × Bool → ℕ × Bool)
    (cR : CExpr (𝐓₀).signature) (hc : cR.PortsMoved wsR ws g)
    (hkept : cR.TablesAll fun l s t => DI.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ copyL) :
    cR.TablesAll (TabsAgree (RouteLiftTabC X (routeEx X) wsR I hpos (d := d))
      (fun l s t => RouteLiftTabC X (DI.liftX copyL) ws I hpos (d := d) l (g s) (g t))
      (routeLiftTabF X (routeEx X) wsR I couponOutL (d := d))
      (fun l s t => routeLiftTabF X (DI.liftX copyL) ws I couponOutL (d := d) l (g s) (g t))) := by
  have hboth : cR.TablesAll fun l s t => (CExpr.table (S := (𝐓₀).signature) l s t).PortsMoved wsR ws g ∧
      DI.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ copyL := by
    have hP : ∀ c : CExpr (𝐓₀).signature, c.PortsMoved wsR ws g →
        c.TablesAll (fun l s t => DI.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ copyL) →
        c.TablesAll fun l s t => (CExpr.table (S := (𝐓₀).signature) l s t).PortsMoved wsR ws g ∧
          DI.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ copyL := by
      intro c
      induction c with
      | table l s t => exact fun h1 h2 => ⟨h1, h2⟩
      | comp f g' ihf ihg => exact fun h1 h2 => ⟨ihf h1.1 h2.1, ihg h1.2 h2.2⟩
      | tensor f g' ihf ihg => exact fun h1 h2 => ⟨ihf h1.1 h2.1, ihg h1.2 h2.2⟩
      | _ => exact fun _ _ => trivial
    exact hP cR hc hkept
  refine tablesAll_imp (fun l s t h => ?_) cR hboth
  obtain ⟨⟨hs, ht⟩, hk⟩ := h
  have he : (DI.liftX copyL).table l (portWordAt wsR s) (portWordAt wsR t) =
      (routeEx X).table l (portWordAt wsR s) (portWordAt wsR t) := DI.liftTable_eq copyL hk
  refine ⟨fun ρ τ σ => ?_, fun ρ τ σ => ?_⟩
  · have e1 := LiftedLetters.liftTabC_movedPorts (𝐋) I (routeTD_laws X 𝐑) 𝐡𝐫 (DI.liftX copyL) (fun _ => false)
      (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) 𝐭𝐜 l hs ht ρ τ σ
    have e2 : (𝐋).liftTabC I (routeTD_laws X 𝐑) 𝐡𝐫 (DI.liftX copyL) wsR (fun _ => false)
        (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) 𝐭𝐜 l s t ρ τ σ =
        (𝐋).liftTabC I (routeTD_laws X 𝐑) 𝐡𝐫 (routeEx X) wsR (fun _ => false)
        (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) 𝐭𝐜 l s t ρ τ σ := by
      exact LiftedLetters.liftTabC_congr_entry (𝐋) I (routeTD_laws X 𝐑) 𝐡𝐫 (fun _ => false)
        (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos) 𝐭𝐜 wsR l rfl s t he ρ τ σ
    exact (e1.trans e2).to_iff
  · have e1 := LiftedLetters.liftTabF_movedPorts (𝐋) I (routeTD_laws X 𝐑) 𝐡𝐫 (DI.liftX copyL) couponOutL l hs ht
      ρ τ σ
    have e2 : (𝐋).liftTabF I (routeTD_laws X 𝐑) 𝐡𝐫 (DI.liftX copyL) wsR couponOutL l s t ρ τ σ =
        (𝐋).liftTabF I (routeTD_laws X 𝐑) 𝐡𝐫 (routeEx X) wsR couponOutL l s t ρ τ σ := by
      exact LiftedLetters.liftTabF_congr_entry (𝐋) I (routeTD_laws X 𝐑) 𝐡𝐫 couponOutL wsR l s t he ρ τ σ
    exact e1.trans e2

/-- **The coupon outputs at the lifts of the route**: the outputs by kind of the typed datum. -/
abbrev routeCouponOutL (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜)) (hpos : ∀ a, 0 < (𝐓).readerCount a)
    (un : Fin (𝐓).letters → Fin (𝐓₀).letters) (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x)) :
    Equiv.Perm (ClassVariant D DL DR C) → Fin (𝐓₀).signature.coupons → (𝐓).Perms → TSel (𝐓₀).readerCount →
      TSel (𝐓₀).readerCount :=
  couponOutLOf 𝐋 (𝐓₀).readerCount 𝐡𝐫 un hun I (typedCouponOut (routeTD X 𝐑) 𝐟 𝐜 hpos)

omit DI in
/-- **Every live labelling of a moved text of a replay of the route reads the walk tuple** (Sections 13 and 14; the
hypothesis `hliveA` of the root of the walk at one text). At a text
`cR.mapAddr g` moving a replay `cR` whose table nodes read kept entries off COPY of island data `DI` (leaf labels those
of the island cores, leaf words on old letters): the network at the lifts has the node facts of the strands
(`liftedStrandInputs_routeAt`, the coupons carrying the positions off the summed letters by `routeTD_couponFlowS`); the
replay, anchored over the network at the lifts with the table clauses over the expansion of the route
(`anchoredCL_routeLift`), is anchored with those of the network at the moved ports (`routeTabsAgree`,
`anchoredCL_congr_tab`). A tuple of `Z_*` of the moved text has a compatible turn tuple, a compatible turn tuple of the
replay over the expansion of the route (`strandCompatibleCL_routeLift`, `strandCompatibleCL_congr_tab`); the replay is
then compatible at the turn tuple of its oracle (`hcompatR`), hence so is the moved text, and that tuple is the walk
tuple at a compatible replay tuple (`hden`). So
`liveAgrees_route_liftX` applies at the walk tuple. -/
theorem liveAgrees_routeReplay (M : MoritaLines (𝐓) (routeTD_laws X 𝐑)) {states : Set MacroState}
    (DI : RouteIslandC (routeDatumAt X 𝐑) (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite)
      (routeTD_laws X 𝐑) (routeTwist X 𝐑) M (routeRail X) (routeTableSide X).table (routeTable X 𝐑)
      (routeTableSide X).NT states)
    (hleafL : ∀ l sh, routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel l = some (.dl sh) →
      DI.leafL l = true)
    (hZs : ∀ Z ∈ DI.Zs, ∀ y ∈ Z, y.1 ∈ (routeTable X 𝐑).oldLetters)
    (hpos : ∀ a, 0 < (𝐓).readerCount a) (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (𝐓).readerCount x = (𝐓₀).readerCount (un x)) (hunlo : ∀ l a, un ((𝐋).lo l a) = a)
    (I : (𝐋).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (routeTypedCouponsOf X 𝐑))
    {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (hr : ∀ a, (𝐓₀).readerCount a ≤ d) (hrT : ∀ a, (𝐓).readerCount a ≤ d)
    (hA : TwistLaws (𝐓) (routeTwist X 𝐑) 𝔞) (hT : TwistsLetters (routeTwist X 𝐑) (𝐋) (routeTD_laws X 𝐑))
    (hR : TwistsReaders (routeTwist X 𝐑) (𝐋) (𝐓₀).readerCount 𝐡𝐫) (hact1 : ∀ t, 𝔞 t 1 = 1)
    (hcupT : ∀ w, readSlots (readCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w) =
      (readsSlots ((w ++ WordNode.dualWord w).map (routeDatumAt X 𝐑).lo)).map
        (· + (1 + Expr.arity (wordCup (routeDatumAt X 𝐑).lo 𝔠𝔲 w))))
    (hcapS : ∀ a, readSlots (𝔠𝔞 a) = [])
    {ws wsR : WordProgram} (g : ℕ × Bool → ℕ × Bool) (cR : CExpr (𝐓₀).signature) (hc : cR.PortsMoved wsR ws g)
    (hkept : cR.TablesAll fun l s t => DI.Keep l (portWordAt wsR s) (portWordAt wsR t) ∧ l ≠ 𝐜𝐩)
    (hocc : cR.OccsAll fun k => 𝐩𝐜 k = routeCarry X k)
    (hanchR : (𝐋).AnchoredCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) wsR)
      (EvenProg.outPC 𝐋 (routeEx X) wsR) (DI.liftX 𝐜𝐩) wsR 𝔠𝔲
      (routeCouponOutL X I hpos un hun) 𝐩𝐜 (RouteLiftTabC X (routeEx X) wsR I hpos)
      (routeLiftTabF X (routeEx X) wsR I (routeCouponOutL X I hpos un hun)) (fun _ _ _ => []) 1 cR)
    (ho : CExpr.OccReadS 𝐩𝐜 (cR.mapAddr g))
    (hbl : CExpr.SumBlindC (DI.liftX 𝐜𝐩) ws 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) (cR.mapAddr g))
    {e₀ : OExpr (𝐓₀).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) ws (cR.mapAddr g) = some (⟨[], [], e₀⟩, ps))
    {A : SelAlg (𝐓)} {O : ℕ → A.Sel} {AR : SelAlg (𝐓)} {OR : ℕ → AR.Sel} (y : List (Fin d))
    (ht : (oracleTurns hrT A O (cR.mapAddr g) 0).length =
      (wordCoords ws (routeEx X) ((routeDatumAt X 𝐑).routeWp 𝐟 𝐜 (routeRail X) (routeTableSide X).table ws)
        (cR.mapAddr g)).length)
    (hcompatR : ∀ t' : List (Fin d), t'.length = nTurns (routeEx X) wsR 𝔠𝔲 cR →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) wsR)
        (EvenProg.outPC 𝐋 (routeEx X) wsR) (routeEx X) wsR 𝔠𝔲
        (routeCouponOutL X I hpos un hun) (routeCarry X) (RouteLiftTabC X (routeEx X) wsR I hpos)
        (routeLiftTabF X (routeEx X) wsR I (routeCouponOutL X I hpos un hun)) 1 cR y t' [] →
      (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) wsR)
        (EvenProg.outPC 𝐋 (routeEx X) wsR) (routeEx X) wsR 𝔠𝔲
        (routeCouponOutL X I hpos un hun) (routeCarry X) (RouteLiftTabC X (routeEx X) wsR I hpos)
        (routeLiftTabF X (routeEx X) wsR I (routeCouponOutL X I hpos un hun)) 1 cR y (oracleTurns hrT AR OR cR 0) [])
    (hden : (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 (EvenProg.inPC 𝐋 (routeEx X) wsR)
        (EvenProg.outPC 𝐋 (routeEx X) wsR) (routeEx X) wsR 𝔠𝔲
        (routeCouponOutL X I hpos un hun) (routeCarry X) (RouteLiftTabC X (routeEx X) wsR I hpos)
        (routeLiftTabF X (routeEx X) wsR I (routeCouponOutL X I hpos un hun)) 1 cR y (oracleTurns hrT AR OR cR 0) [] →
      oracleTurns hrT A O (cR.mapAddr g) 0 = oracleTurns hrT AR OR cR 0) :
    ∀ ℓ : Expr.Labels (𝐓).Perms (𝐓₀).readerCount e₀,
      (𝐓).LiftConsistentNode (routeTD_laws X 𝐑) (𝐋).dim (𝐋).σ ((𝐋).passage (routeTD_laws X 𝐑))
        (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) 𝔞 (𝐓₀).readerCount 1 e₀ ℓ →
      Agrees code hr e₀ ℓ ps y →
      twRecord (𝐓) (routeTD_laws X 𝐑) (𝐋) (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (routeTwist X 𝐑) (𝐓₀).readerCount
        ((𝐋).liftedReader (𝐓₀).readerCount 𝐡𝐫) e₀ ℓ ≠ 0 →
      Agrees code hr e₀ ℓ (wordCoords ws (routeEx X) ((routeDatumAt X 𝐑).routeWp 𝐟 𝐜 (routeRail X)
        (routeTableSide X).table ws) (cR.mapAddr g)) (oracleTurns hrT A O (cR.mapAddr g) 0) := by
  have hLI := liftedStrandInputs_routeAt X M DI hleafL hZs hpos un hun hunlo I hI (routeTD_couponFlowS X hpos) ws
    code hr hrT
  have hTA := routeTabsAgree X DI I hpos (routeCouponOutL X I hpos un hun) 𝐜𝐩 (d := d) g cR hc hkept
  have hanch := anchoredCL_congr_tab (𝐋) 𝐡𝐫 code 𝔞 _ _ (DI.liftX 𝐜𝐩) wsR 𝔠𝔲 (routeCouponOutL X I hpos un hun) 𝐩𝐜
    _ _ _ _ (fun _ _ _ => []) 1 cR hTA hanchR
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
  refine liveAgrees_route_liftX DI 𝐜𝐩 𝐡𝐫 hr hLI hA hT hR hact1 hcupT hcapS
    (fun c _ _ hE' => inPC_eq_wordPerm (𝐋) (DI.liftX 𝐜𝐩) ws c hE')
    (fun c _ _ hE' => outPC_eq_wordPerm (𝐋) (DI.liftX 𝐜𝐩) ws c hE') g cR hc hkept
    (tabCR := fun l s t => RouteLiftTabC X (DI.liftX 𝐜𝐩) ws I hpos l (g s) (g t))
    (tabFR := fun l s t => routeLiftTabF X (DI.liftX 𝐜𝐩) ws I (routeCouponOutL X I hpos un hun) l (g s) (g t))
    (inPR := EvenProg.inPC 𝐋 (routeEx X) wsR)
    (outPR := EvenProg.outPC 𝐋 (routeEx X) wsR)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hin hout hanch ho hbl hE y _ ht ?_
  rintro ⟨t', htl, hct⟩
  have htR := hcompatR t' (htl.trans hlen) ((hmove t').mp hct)
  rw [hden htR]
  exact (hmove _).mpr htR

end Route

end SymPlGH.Record.Direct
