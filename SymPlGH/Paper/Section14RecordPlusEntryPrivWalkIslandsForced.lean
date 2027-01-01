module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsNat
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableT
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGates

/-!
# The island table of `D⁺` at the kit is forced at the typed datum (Section 14.10, Lemma 14.37)

The island table of the probes of the evaluation of `D⁺` at the kit (`kitIslandTableI`) holds the closures of the
charts of the vacua of the bank wires at their labels, read by the closure keys of the dual strings (`kitCloseTableI`),
and the unit, the split, the strips and the leaves of the island cores of the route, as expressions of `D⁺`; with the
table of `D⁺` at the label of the transports it is the table `plusIslandTableI` of the island data of `D⁺`. Where the
island table of the evaluation has an entry from the closure keys of the dual strings or from the route, the two
tables agree (`plusIslandTableI_eq`).

Every entry of `plusIslandTableI` is forced at the typed datum of `D⁺` at every lift up to its read layers
(`plusIslandI_forced`): the transports by `plusTableT_forcedRByT`, the closures by `plusClosure_liftNatural`, and the
entries of the route, read through the coupons of the route in `D⁺` (`forcedRBy_mapSig`), because the genuine cups
and caps, the passages of the dual rails, COPY, the closures and the transports of the route are natural at the typed
datum of `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The coupons of the old datum -/

namespace EvenDatumCore'

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → K') {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **An expression of the datum read in the datum with further coupons is forced by a law** exactly when it is
forced by the law read through the old coupons. -/
theorem forcedRBy_oldExpr (good : Fin ((withKeys C ks words table).datum f conj).signature.coupons → Prop)
    {u v : List (Fin (2 * names.length))} (x : OExpr (C.datum f conj).signature u v) :
    ForcedRBy good (oldExpr C ks words table f conj x) ↔
      ForcedRBy (fun k => good (oldSig C ks words table f conj k)) x :=
  forcedRBy_mapSig good _ _ _ x

end EvenDatumCore'

section IslandOf

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

attribute [local irreducible] routeDatumAt plusCore in
/-- An entry of a table of the route is an entry of the island table of `D⁺`, read in `D⁺`. -/
theorem plusIslandOf_of_some
    {rt : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X R).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo))}
    {l : ℕ} {u v : Word}
    {x : OExpr ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature
      (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo)}
    (hx : rt l u v = some x) :
    plusIslandOf X R ex rt l u v = some (castSource (congrArg (List.map · u) (routeLo_eq_plusLo X R ex))
      (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X R ex)) (plusOldExpr X R ex x))) := by
  unfold plusIslandOf
  exact congrArg (Option.map _) hx

attribute [local irreducible] routeDatumAt plusCore in
/-- Where a table of the route has no entry, the island table of `D⁺` has none. -/
theorem plusIslandOf_of_none
    {rt : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X R).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo))}
    {l : ℕ} {u v : Word} (hx : rt l u v = none) : plusIslandOf X R ex rt l u v = none := by
  unfold plusIslandOf
  exact (congrArg (Option.map _) hx).trans rfl

/-- **An expression of the route read in `D⁺` is forced by a law** exactly when it is forced by the law read through
the coupons of the route in `D⁺`. -/
theorem forcedRBy_plusOldExpr (good : Fin (plusRD X R ex).signature.coupons → Prop)
    {u v : List (Fin (2 * (routeKeyData X R).names.length))}
    (x : OExpr ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature
      u v) :
    ForcedRBy good (plusOldExpr X R ex x) ↔ ForcedRBy (fun k => good (EvenDatumCore'.oldSig (routeDatumAt X R)
      (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R)) (plusTable (routeTable X R)
      (routeKeyData X R)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) k)) x :=
  EvenDatumCore'.forcedRBy_oldExpr (routeDatumAt X R) (plusKeysAt X R ex)
    (plusWords (routeTable X R) (routeKeyData X R)) (plusTable (routeTable X R) (routeKeyData X R))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) good x

attribute [local irreducible] routeDatumAt plusCore in
/-- **An entry of the route read in `D⁺` is forced by a law** when its expression in `D⁺` is. -/
theorem plusOldEntry_forcedRBy (good : Fin (plusRD X R ex).signature.coupons → Prop) {u v : Word}
    {e₀ : OExpr ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).signature
      (u.map (routeDatumAt X R).lo) (v.map (routeDatumAt X R).lo)}
    (H : ForcedRBy good (plusOldExpr X R ex e₀)) :
    ForcedRBy good (castSource (congrArg (List.map · u) (routeLo_eq_plusLo X R ex))
      (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X R ex)) (plusOldExpr X R ex e₀))) :=
  (forcedRBy_castSource _ _).mpr ((forcedRBy_castTarget _ _).mpr H)

end IslandOf

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)

/-! ## The island table of the probes -/

/-- The closure keys of the dual strings of the bank wires of both sides at their labels. -/
def kitCloseKeysI : List (ℕ × PlusKey) :=
  [false, true].flatMap fun s => (V.banks s).map fun b => (kitCloseLabel X B V s b, closureKey X B V s b false)

/-- **The closure entries of the island table of the probes**: at the label of the closure of a bank wire, the closure
key of the dual string with the two words, as its coupon. -/
def kitCloseTableI (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))) :=
  (kitCloseKeysI X B V).findSome? fun p =>
    if p.1 = l then plusCouponAt X 𝐑 𝐱 (keyAt X 𝐑 𝐱 p.2 u v) u v else none

/-- **The island table of the probes at the kit**: the closure entries of the dual strings, then the core entries of
the route as expressions of `D⁺`. -/
def kitIslandTableI (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))) :=
  (kitCloseTableI X B V l u v).orElse fun _ => plusIslandOf X 𝐑 𝐱 (kitCoreTable X) l u v

/-- **The table of the island data of `D⁺`**: the table of `D⁺` at the transport label and the island table of the
probes elsewhere. -/
abbrev plusIslandTableI :
    ℕ → (u v : Word) → Option (OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))) :=
  plusEvalTableT X 𝐑 𝐱 (kitIslandTableI X B V)

/-- The closure keys of the dual strings are closure keys of the kit. -/
theorem kitCloseKeysI_sub {p : ℕ × PlusKey} (hp : p ∈ kitCloseKeysI X B V) : p ∈ kitCloseKeys X B V := by
  simp only [kitCloseKeysI, kitCloseKeys, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hp ⊢
  obtain ⟨s, hs, b, hb, rfl⟩ := hp
  exact ⟨s, hs, b, hb, Or.inl rfl⟩

/-- **An entry of the island table of the probes off the closure keys of the undualled strings is an entry of the
island table of the evaluation**, when the island table of the evaluation reads a closure key of a dual string or no
closure key there. -/
theorem kitIslandTableI_eq_of_close {l : ℕ} {u v : Word}
    (h : kitCloseTable X B V l u v = kitCloseTableI X B V l u v) :
    kitIslandTableI X B V l u v = kitIslandTable X B V l u v := by
  unfold kitIslandTableI kitIslandTable
  rw [h]

/-! ## Forcedness -/

attribute [local irreducible] plusTD

set_option hygiene false in
local notation "𝐋𝐍𝐤" => RouteLiftNat (plusCore X (routeTyping X) (kitExtra X B V))
  (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X (routeTyping X) (kitExtra X B V))
  (plusTwist X (routeTyping X) (kitExtra X B V))

theorem plusOldSig_datumCup (b : Fin (2 * (routeKeyData X 𝐑).names.length)) :
    EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱) (plusWords 𝕋 (routeKeyData X 𝐑))
      (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 (datumCup ((routeDatumAt X 𝐑).datum 𝐟 𝐜) b) =
      datumCup (plusRD X 𝐑 𝐱) b :=
  EvenDatumCore'.oldSig_datumCup _ _ _ _ _ _ b

theorem plusOldSig_datumCap (b : Fin (2 * (routeKeyData X 𝐑).names.length)) :
    EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱) (plusWords 𝕋 (routeKeyData X 𝐑))
      (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 (datumCap ((routeDatumAt X 𝐑).datum 𝐟 𝐜) b) =
      datumCap (plusRD X 𝐑 𝐱) b :=
  EvenDatumCore'.oldSig_datumCap _ _ _ _ _ _ b

/-- The law of the coupons of the route read in `D⁺`. -/
abbrev plusOldNat : Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature.coupons → Prop := fun k =>
  (𝐋𝐍𝐤) (EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱) (plusWords 𝕋 (routeKeyData X 𝐑))
    (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 k)

/-- **Every entry of the table of the route is forced, read in `D⁺`**, at the typed datum of `D⁺` at every lift up to
its read layers. -/
theorem routeTableSide_forcedOld (l : ℕ) (u v : Word)
    (e : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo))
    (he : (routeTableSide X).table l u v = some e) : ForcedRBy (plusOldNat X B V) e := by
  rw [routeTableSide_table] at he
  refine (routeCouponsAt X 𝐑).routeCoreTable_forcedRBy 𝐟 𝐜 (routeNames_nodup X 𝐑) (routeRail X)
    (𝕋).transportLabel (routeStripAt X 𝐑 𝐟 𝐜) (routeChartAt X 𝐑 𝐟 𝐜) (good := plusOldNat X B V)
    (fun b => ?_) (fun b => ?_) (fun sh z => ?_) (fun j hj => ?_) (fun j j' hj hj' hjj => ?_)
    (fun sh ch u v h hv => ?_) (fun x hx M => ?_) (fun sh u v e h => by cases h) (fun l' u v e h => by cases h)
    l u v e he
  · show (𝐋𝐍𝐤) _
    refine (congrArg (𝐋𝐍𝐤) (plusOldSig_datumCup X B V b)).mpr ?_
    exact routeLiftNatural_datumCup (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_unit X 𝐑 𝐱)
      (plusCore_rangeSection X 𝐑 𝐱) (plusTD_rangeSection X 𝐑 𝐱) b
  · show (𝐋𝐍𝐤) _
    refine (congrArg (𝐋𝐍𝐤) (plusOldSig_datumCap X B V b)).mpr ?_
    exact routeLiftNatural_datumCap (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_unit X 𝐑 𝐱)
      (plusCore_rangeSection X 𝐑 𝐱) (plusTD_rangeSection X 𝐑 𝐱) b
  · show (𝐋𝐍𝐤) _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusRot_liftNat X 𝐑 𝐱 sh z
  · show (𝐋𝐍𝐤) _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusOne_liftNat X 𝐑 𝐱 j hj
  · show (𝐋𝐍𝐤) _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusDup_liftNat X 𝐑 𝐱 j j' hj hj' hjj
  · show (𝐋𝐍𝐤) _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusClose_liftNat X 𝐑 𝐱 h hv
  · show (𝐋𝐍𝐤) _
    rw [RouteCoupons.tp, EvenDatumCore'.oldSig_tableCoupon]
    exact plusTp_liftNat X 𝐑 𝐱 x hx M

/-- **A closure entry of the island table of the probes is forced by a law** that the closure coupons of the dual
strings satisfy. -/
theorem kitCloseTableI_forcedRBy (good : Fin (plusRD X 𝐑 𝐱).signature.coupons → Prop)
    (hclose : ∀ s b, b ∈ V.banks s → ∀ h, good (keyCoupon X 𝐑 𝐱 (closureKey X B V s b false) h))
    {l : ℕ} {u v : Word} {e₀ : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))}
    (hc : kitCloseTableI X B V l u v = some e₀) : ForcedRBy good e₀ := by
  obtain ⟨p, hp, hpe⟩ := List.exists_of_findSome?_eq_some hc
  split_ifs at hpe with hpl
  obtain ⟨k, hk, hkey, hke⟩ := plusCouponAt_eq_some X 𝐑 𝐱 hpe
  rw [hke, forcedRBy_castTarget, forcedRBy_castSource]
  simp only [kitCloseKeysI, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  obtain ⟨s, -, b, hb, rfl⟩ := hp
  unfold keyAt at hkey
  split_ifs at hkey with hmem
  cases hkey
  exact hclose s b hb hmem.1

/-- An entry of the core table of the kit is an entry of the table of the route. -/
theorem kitCoreTable_routeTableSide {l : ℕ} {u v : Word}
    {e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo)}
    (hk : kitCoreTable X l u v = some e₀) : (routeTableSide X).table l u v = some e₀ := by
  by_cases hcl : ∀ k, routeCoreOf (𝕋) (𝕋).islandLabel l = some k → ∃ s ch, k = .cl s ch
  · rw [kitCoreTable_eq_none X hcl] at hk
    cases hk
  · push Not at hcl
    obtain ⟨k, hk', hnot⟩ := hcl
    rw [kitCoreTable_of_core X hk' (fun s ch h => hnot s ch h)] at hk
    exact hk

/-- **Every entry of the island table of the probes is forced by a law** that the closure coupons of the dual strings
satisfy and that forces the entries of the route read through the coupons of the route in `D⁺`. -/
theorem kitIslandTableI_forcedRBy (good : Fin (plusRD X 𝐑 𝐱).signature.coupons → Prop)
    (hclose : ∀ s b, b ∈ V.banks s → ∀ h, good (keyCoupon X 𝐑 𝐱 (closureKey X B V s b false) h))
    (hold : ∀ l u v e₀, (routeTableSide X).table l u v = some e₀ →
      ForcedRBy (fun k => good (EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱)
        (plusWords 𝕋 (routeKeyData X 𝐑)) (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 k)) e₀)
    {l : ℕ} {u v : Word} {e' : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))}
    (he : kitIslandTableI X B V l u v = some e') : ForcedRBy good e' := by
  unfold kitIslandTableI at he
  cases hc : kitCloseTableI X B V l u v with
  | some e₀ =>
      rw [hc] at he
      simp only [Option.orElse_some, Option.some.injEq] at he
      subst he
      exact kitCloseTableI_forcedRBy X B V good hclose hc
  | none =>
      rw [hc] at he
      simp only [Option.orElse_none] at he
      cases hk : kitCoreTable X l u v with
      | none =>
          rw [plusIslandOf_of_none X 𝐑 𝐱 hk] at he
          cases he
      | some e₀ =>
          have he' := Option.some.inj ((plusIslandOf_of_some X 𝐑 𝐱 hk).symm.trans he)
          subst he'
          refine plusOldEntry_forcedRBy X 𝐑 𝐱 good ?_
          exact (forcedRBy_plusOldExpr X 𝐑 𝐱 good e₀).mpr (hold l u v e₀ (kitCoreTable_routeTableSide X hk))

/-- **Every entry of the table of the island data of `D⁺` is forced at the typed datum at every lift up to its read
layers.** -/
theorem plusIslandI_forced : ∀ (l : ℕ) (u v : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))),
    plusIslandTableI X B V l u v = some e' → ForcedRBy (𝐋𝐍𝐤) e' := by
  intro l u v e' he
  by_cases hl : l = plusTrLabel X 𝐑
  · subst hl
    rw [plusIslandTableI, plusEvalTableT_tr] at he
    exact plusTableT_forcedRByT X 𝐑 𝐱 _ u v e' he
  rw [plusIslandTableI, plusEvalTableT_ne X 𝐑 𝐱 _ hl] at he
  exact kitIslandTableI_forcedRBy X B V (𝐋𝐍𝐤) (fun s b hb h => plusClosure_liftNatural X B V s hb h)
    (routeTableSide_forcedOld X B V) he

end Kit

end SymPlGH.Paper.Section14Record
