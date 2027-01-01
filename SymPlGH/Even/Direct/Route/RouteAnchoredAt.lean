module

public import SymPlGH.Even.Direct.Route.RouteAnchoredLift
public import SymPlGH.Even.Direct.Route.RouteCouponLeaves
public import SymPlGH.Even.Direct.Route.RouteNodesL
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Typed.TypedCoreSummed

/-!
# The compiled replay of the route is anchored over the network at the lifts

Lemma 14.34, in the labelled frame of Lemma 14.24.

The compiled replay of a state of the route with the readers at the cuts is anchored at every right lift over the
expansion of the route with the coupons of the route carrying the strands (`anchoredCL_replay`). Its occurrences are
coupons of occurrence keys (`occsAll_compressReplayC`), at which neither the coupons of the route carrying the strands
nor those pulled back from the typed datum carry (`routeCarry_eq_pullCarries_occ`). When its table nodes read kept
entries off COPY, the network at the lifts agrees with the table of the route at them. So the compiled replay is
anchored over the network at the lifts with the carrying coupons pulled back from the typed datum
(`anchoredCL_routeLift`, the input `hanchR` of `liveAgrees_route_liftX`).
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
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))
set_option hygiene false in
/-- The genuine cups of the letters of the untyped datum. -/
local notation "𝔠𝔲" => letterCupOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
  ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

/-- **At the coupon of an occurrence key the coupons of the route carrying the strands and those pulled back from the
typed datum agree**: neither carries. -/
theorem routeCarry_eq_pullCarries_occ {i : Fin (routeCatalogue (routeKeyData X 𝐑) (T := routeTable X 𝐑)).coupons}
    {l : ℕ} {u v : Word}
    (hi : (routeCatalogue (routeKeyData X 𝐑) (T := routeTable X 𝐑)).keys[i] = CouponKey.occ l u v) :
    𝐩𝐜 ((routeDatumAt X 𝐑).tableCoupon 𝐟 𝐜 (Fin.cast (routeCouponsAt X 𝐑).coupons i)) =
      routeCarry X ((routeDatumAt X 𝐑).tableCoupon 𝐟 𝐜 (Fin.cast (routeCouponsAt X 𝐑).coupons i)) := by
  have hk : (routeCouponsAt X 𝐑).idxKey (Fin.cast (routeCouponsAt X 𝐑).coupons i) = CouponKey.occ l u v := by
    unfold RouteCoupons.idxKey
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact hi
  rw [pullCarries_table]
  change _ = (routeCouponsAt X 𝐑).routeCarries 𝐟 𝐜 ((routeDatumAt X 𝐑).tableCoupon 𝐟 𝐜 _)
  rw [RouteCoupons.routeCarries_table, hk]
  rfl

/-- **The occurrences of the compiled replay of a state of the route are coupons at which the two carrying tests
agree** (Lemma 14.34): they are coupons of occurrence keys of the node tables, and the compiled caps hold
none. -/
theorem routeCompressReplayC_occsAll_carries (Dd : ReplayDeco) (p : MacroState) :
    (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X 𝐑) Dd.progOf Dd.addrOf Dd.raOf
      (decoCapOf (routeTableSide X).NT Dd) p).OccsAll fun k => 𝐩𝐜 k = routeCarry X k := by
  refine occsAll_compressReplayC _ _ _ _ _ _ _ p (fun _ _ _ _ => trivial) (fun _ _ _ h => ?_) (fun _ _ _ _ h => ?_)
    (fun _ => occsAll_cutCap _ _ _)
  · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    exact routeCarry_eq_pullCarries_occ X (Catalogue.occOf_eq_some _ hi)
  · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    exact routeCarry_eq_pullCarries_occ X (Catalogue.occOf_eq_some _ hi)

variable {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
  (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr (routeRd X).signature → H)
  (couponOutL : H → Fin (routeRd X).signature.coupons → RT.Perms → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (routeRd X).readerCount →
    TSel (routeRd X).readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (Dd : ReplayDeco) (P : MacroState)

set_option hygiene false in
/-- The compiled replay of the state. -/
local notation "𝐫" => compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf
  Dd.addrOf Dd.raOf (decoCapOf (routeTableSide X).NT Dd) P

/-- **The compiled replay of a state of the route is anchored over the network at the lifts** (Lemma 14.34 in the
labelled frame of Lemma 14.24): `anchoredCL_replay` over the expansion of the route
with the coupons carrying the strands, moved to the network at the lifts off the label `copyL` of COPY, whose entries
are those of the table of the route at the table nodes of the replay (`hkept`, `anchoredCL_congr_tables`), and to the
carrying coupons pulled back from the typed datum, which agree with the coupons carrying the strands at the occurrences
of the replay (`routeCompressReplayC_occsAll_carries`, `anchoredCL_congr_carries`). -/
theorem anchoredCL_routeLift
    {laws : ((routeTD X 𝐑).datum 𝐟 𝐜).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) → Matrix ((routeTD X 𝐑).datum 𝐟 𝐜).Reg ((routeTD X 𝐑).datum 𝐟 𝐜).Reg
      (routeLetters X).K.K}
    {M : MoritaLines ((routeTD X 𝐑).datum 𝐟 𝐜) laws} {states : Set MacroState}
    (DI : RouteIslandC (routeDatumAt X 𝐑) (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite) laws B M
      (routeRail X) (routeTableSide X).table (routeTable X 𝐑) (routeTableSide X).NT states) (copyL : ℕ)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel (routeRd X).readerCount),
      tu.letters = (routeRd X).signature.input k → (couponOutL ρ k g tu).letters = (routeRd X).signature.output k)
    (hact1 : ∀ t, act t 1 = 1) (well : P.1.WellFormed) (opp : P.1.OppositeEnds)
    (hprog : ∀ e ∈ P.1.ribbonNames, Dd.addrOf P e < (Dd.progOf P).length ∧
      (eraseDecorated (Dd.progOf P)).word (Dd.addrOf P e) = macroWord P.1 e)
    (capN : CapsRead (routeEx X) (compressWords Dd.progOf Dd.addrOf P) 𝔠𝔲 (Dd.addrOf P) (P.1.2.2.flatMap (·.2)))
    (hLC : LabelComponents Tab listOne tsrc P) (hold : ∀ y ∈ drawingPositions P.1, OldPlace Tab P y)
    (hlab : ∀ y ∈ drawingPositions P.1, (positionLabel P y).isSome)
    (hrows : ∀ x ∈ eliminate (Dd.progOf P).length (Dd.addrOf P) P.1.ribbonNames.length
      (drawingNodes P.1 (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X 𝐑) Dd.progOf Dd.addrOf
        Dd.raOf (decoCapOf (routeTableSide X).NT Dd) P)), x.1 = [])
    (intlSides : MacroVertex → List (Bool × ℕ))
    (hint1 : ∀ v ∈ P.1.2.2, ∀ s ∈ intlSides v, ∀ w ∈ P.1.2.2, ∀ q ∈ w.2, s ≠ (q.2, q.1))
    (hint2 : P.1.2.2.Pairwise fun v w => ∀ s ∈ intlSides v, s ∉ intlSides w)
    (hv : ∀ v ∈ P.1.2.2, NodeStrandFactsL (routeEx X) (compressWords Dd.progOf Dd.addrOf P) (Dd.addrOf P) 𝔠𝔲
        (routeCarry X) tabC tabF tabOrig tabSteps Tab listOne tsrc P
        (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X 𝐑) Dd.progOf Dd.addrOf Dd.raOf
          (decoCapOf (routeTableSide X).NT Dd) P)
        (nodeExprC (routeTableSide X).NT (routeTable X 𝐑) P.1.1 (compressWords Dd.progOf Dd.addrOf P) (Dd.addrOf P)
          (Dd.raOf P) (decoCapOf (routeTableSide X).NT Dd P) v) v ∨
      OwnerFormL TL hreaders code act inProgram outP (routeEx X) (compressWords Dd.progOf Dd.addrOf P) 𝔠𝔲 couponOutL
        (routeCarry X) tabC tabF Tab listOne tsrc P
        (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X 𝐑) Dd.progOf Dd.addrOf Dd.raOf
          (decoCapOf (routeTableSide X).NT Dd) P) (fun e => (macroWord P.1 e).length)
        (readIndex (compressWords Dd.progOf Dd.addrOf P) (Dd.addrOf P) (readEnd (compressDeco Dd.progOf Dd.addrOf P))
          (startPieces Dd.progOf Dd.addrOf P)) intlSides v)
    (hkept : (𝐫).TablesAll fun l s t => DI.Keep l (portWordAt (compressWords Dd.progOf Dd.addrOf P) s)
      (portWordAt (compressWords Dd.progOf Dd.addrOf P) t) ∧ l ≠ copyL)
    (intl : ℕ → Word → Word → List ℕ) (ρ : H) :
    TL.AnchoredCL hreaders code act inProgram outP (DI.liftX copyL) (compressWords Dd.progOf Dd.addrOf P) 𝔠𝔲 couponOutL 𝐩𝐜
      tabC tabF intl ρ 𝐫 := by
  have hA := anchoredCL_replay TL hreaders code act inProgram outP (routeEx X) 𝔠𝔲 couponOutL (routeCarry X) tabC tabF
    tabOrig tabSteps Tab listOne tsrc (routeTableSide X).NT (routeTable X 𝐑) Dd.progOf Dd.addrOf Dd.raOf
    (decoCapOf (routeTableSide X).NT Dd) P couponLettersL hact1 well opp hprog capN hLC hold hlab
    P.1.ribbonNames.length hrows intlSides hint1 hint2 hv intl ρ
  have hT : (𝐫).TablesAll fun l s t =>
      DI.liftTable copyL l (portWordAt (compressWords Dd.progOf Dd.addrOf P) s)
          (portWordAt (compressWords Dd.progOf Dd.addrOf P) t) =
        (routeTableSide X).table l (portWordAt (compressWords Dd.progOf Dd.addrOf P) s)
          (portWordAt (compressWords Dd.progOf Dd.addrOf P) t) :=
    tablesAll_imp (fun _ _ _ h => DI.liftTable_eq copyL h) _ hkept
  have hB := anchoredCL_congr_tables TL hreaders code act inProgram outP (routeDatumAt X 𝐑).lo
    ((routeDatumAt X 𝐑).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) (routeTableSide X).table
    (DI.liftTable copyL) (compressWords Dd.progOf Dd.addrOf P) couponOutL (routeCarry X) tabC tabF intl ρ _ hT hA
  exact anchoredCL_congr_carries TL hreaders code act inProgram outP (DI.liftX copyL) (compressWords Dd.progOf Dd.addrOf P)
    𝔠𝔲 couponOutL (routeCarry X) 𝐩𝐜 tabC tabF intl ρ _ (routeCompressReplayC_occsAll_carries X Dd P) hB

end Route

end SymPlGH.Record.Direct
