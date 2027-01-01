module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPIslands
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandsMatP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsKit
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootLiveKit
public import SymPlGH.Even.Direct.Route.RouteMirrorLabelsFull
public import SymPlGH.Paper.Section14RecordPlusEntryTupleCouponSel
public import SymPlGH.Even.Direct.Route.RouteIslandDataL

/-!
# The facts of the island data of the kit read by the probe evaluator (Lemma 14.43)

At the kit, over the island table of `D⁺` (`plusIslandTableI`):
* every word node has its labels fixed by its reader slots at the lifts (`plusIsland_slotsFixL`;
  `RouteIslandC.slotsFixL_wordNodes_route` at the island data of the kit and the coupon image of the lifts of `D⁺`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X (routeTyping X) (kitExtra X B V)).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X B V) Gx,
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram)
  (cOf : Ctx → CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
    ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X B V
/-- The core kinds of the island labels of the route. -/
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐱)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐱)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X B V)
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X 𝐑 𝐱 Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X 𝐑 𝐱 Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X 𝐑 𝐱 Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X) (plusIslandTableI X B V))
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
    (plusTwist X 𝐑 𝐱) ρ k) exprDecoP

/-- The table of the route. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (NT : NodeTables (plusRD X 𝐑 𝐱).signature)

/-- The island data of the kit. -/
local notation "𝐃𝐩" => plusIslandC X B V NT

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)

attribute [local irreducible] plusCore plusTD

include NT in
set_option maxHeartbeats 1000000 in
/-- **Every word node of an expansion over the island table of `D⁺` has its labels fixed by its reader slots at the
lifts**: `RouteIslandC.slotsFixL_wordNodes_route` at the island data of the
kit, the coupon image of the lifts of `D⁺` (`plusTypedImage`), its untwisted table (`plusIslandI_untwistedAll`) and the
typed rail (`routeRailT`). -/
theorem plusIsland_slotsFixL (ws : WordProgram) {d : ℕ} (code : 𝐑𝐓.Perms ↪ Fin d)
    (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d) (hrT : ∀ a, 𝐑𝐓.readerCount a ≤ d) :
    ∀ c : CExpr (plusRD X 𝐑 𝐱).signature, IsWordNode c → ∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v}
      {ps : List ℕ}, CExpr.expandVars 𝐗 ws c = some (E, ps) →
        (𝐓𝐋𝐔).SlotsFixL (plusTD_laws X 𝐑 𝐱) 𝐦𝐚𝐭 (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) (plusRD X 𝐑 𝐱).readerCount
          code hr E.2.2 := by
  have mate := tablePerm_dual D DL DR C X.fixed X.finite
  exact 𝐃𝐩.slotsFixL_wordNodes_route (plusTypedImage X 𝐑 𝐱) (plusIslandI_untwistedAll X B V)
    (plusTwist_unit X 𝐑 𝐱) (plusAct X 𝐑 𝐱) (plusAct_one X 𝐑 𝐱) 𝐡𝐫 (tl := 𝐭𝐥)
    (lo_routeTypedLetter (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱))
    (routeLifted_σ_lo_dual (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱) mate)
    (routeTypedLetter_dual (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱) mate)
    (plusHcupT X 𝐑 𝐱) (fun ρ a => routeTypedCoupon_cap_lo (plusTypedCouponsOf X 𝐑 𝐱) mate ρ a)
    (routeRailT_typed X)
    (fun a => by
      unfold letterCupOf
      rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
      exact SymPlGH.Record.Direct.naturalCoupon_datumCup _ _)
    (fun a => by
      unfold letterCapOf
      rw [SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
      exact SymPlGH.Record.Direct.naturalCoupon_datumCap _ _)
    (untwisted_readCup (R := plusRD X 𝐑 𝐱) (𝐓𝐋𝐔).σ (plusCore X 𝐑 𝐱).lo _
      (routeLifted_σ_lo_dual (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱) mate))
    (fun w => by
      unfold wordCapAt
      split
      · exact untwisted_wordCap (𝐓𝐋𝐔).σ (plusCore X 𝐑 𝐱).lo _
          (untwisted_letterCapOf (R := plusRD X 𝐑 𝐱) (𝐓𝐋𝐔).σ (plusCore X 𝐑 𝐱).lo _
            (routeLifted_σ_lo_dual (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱) mate)) w
      · exact untwisted_readCap (R := plusRD X 𝐑 𝐱) (𝐓𝐋𝐔).σ (plusCore X 𝐑 𝐱).lo _
          (routeLifted_σ_lo_dual (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱) mate) w)
    ws code hr hrT

/-- **Every closure and local entry of the island table of `D⁺` is a local expression of the island evaluation**
(`plusIslandEx`): a closure of a bank wire is the coupon of its closure key (`plusIslandEx_close`), an entry of the
route at a closure, unit or split is listed among the core locals (`plusIslandEx_route`). -/
theorem plusIsland_localEx : ∀ (l : ℕ) (us vs : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (us.map (plusLo X 𝐑 𝐱)) (vs.map (plusLo X 𝐑 𝐱))),
    (coreCloseL 𝐤 l || coreLocalL 𝐤 l) = true → plusIslandTableI X B V l us vs = some e' →
      ∃ i, plusIslandEx X 𝐑 𝐱 i = ⟨_, _, e'⟩ := by
  intro l us vs e' hl he
  obtain ⟨k₀, hk₀⟩ := coreOf_some_of_closeLocal X hl
  rw [plusIslandTableI_core X B V hk₀] at he
  unfold kitIslandTableI at he
  cases hc : kitCloseTableI X B V l us vs with
  | some e₀ =>
      rw [hc] at he
      simp only [Option.orElse_some, Option.some.injEq] at he
      subst he
      obtain ⟨p, hp, hpe⟩ := List.exists_of_findSome?_eq_some hc
      split_ifs at hpe with hpl
      simp only [kitCloseKeysI, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      obtain ⟨s, -, b, hb, rfl⟩ := hp
      have hpe' := hpe
      obtain ⟨k, -, hkey, -⟩ := plusCouponAt_eq_some X 𝐑 𝐱 hpe'
      unfold keyAt at hkey
      split_ifs at hkey with hmem
      have hw : (us, vs) = (B.wl b, [colourAt X 𝐑 s true, colourAt X 𝐑 s false]) := hmem.2.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      have hk := closureKey_mem_kitExtra X B V s hb false
      rw [closureKey_eq] at hk hpe
      exact plusIslandEx_close X 𝐑 𝐱 hk hpe
  | none =>
      rw [hc] at he
      simp only [Option.orElse_none] at he
      cases hk : kitCoreTable X l us vs with
      | none =>
          rw [plusIslandOf_of_none X 𝐑 𝐱 hk] at he
          cases he
      | some e₀ =>
          obtain ⟨k, hkl, -, hat⟩ := kitCoreTable_coreAt X hk
          have hmem := mem_coreLocals (routeCouponsAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) (kitSlAt X) (kitDlAt X)
            (𝕋).islandLabel l us vs e₀ hl fun k' hk' => by
              rw [hkl] at hk'
              cases hk'
              exact hat
          exact plusIslandEx_route X 𝐱 hmem he

/-- **Every leaf entry of the kept table of the island data of the kit is a listed leaf entry of the island evaluation**
(`plusRouteLeavesL`): it is an entry of the route at a leaf label on a word of the leaves, read in `D⁺`. -/
theorem plusIsland_leafRoute : ∀ (l : ℕ) (us vs : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (us.map (plusLo X 𝐑 𝐱)) (vs.map (plusLo X 𝐑 𝐱))),
    coreLeafL 𝐤 l = true → 𝐃𝐩.keptTable l us vs = some e' →
      (⟨_, _, e'⟩ : PlusExprS X 𝐑 𝐱) ∈ plusRouteLeavesL X 𝐑 𝐱 := by
  intro l us vs e' hl hk
  obtain ⟨he, hZ⟩ := 𝐃𝐩.keptTable_some hk
  have hZ' : vs ∈ plusIslandI_Zs X B := hZ hl
  obtain ⟨k₀, hk₀⟩ := coreOf_some_of_leaf X hl
  change plusIslandTableI X B V l us vs = some e' at he
  rw [plusIslandTableI_core X B V hk₀] at he
  unfold kitIslandTableI at he
  cases hc : kitCloseTableI X B V l us vs with
  | some e₀ =>
      exfalso
      obtain ⟨p, hp, hpe⟩ := List.exists_of_findSome?_eq_some hc
      split_ifs at hpe with hpl
      simp only [kitCloseKeysI, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      obtain ⟨s, -, b, hb, rfl⟩ := hp
      have hl' := hl
      change coreLeafL 𝐤 l = true at hl'
      rw [← hpl] at hl'
      unfold coreLeafL at hl'
      rw [kitCloseLabel_coreOf X B V s hb] at hl'
      cases hl'
  | none =>
      rw [hc] at he
      simp only [Option.orElse_none] at he
      cases hk' : kitCoreTable X l us vs with
      | none =>
          rw [plusIslandOf_of_none X 𝐑 𝐱 hk'] at he
          cases he
      | some e₀ =>
          obtain ⟨k, hkl, -, hat⟩ := kitCoreTable_coreAt X hk'
          have hmem := mem_coreLeafEntries (routeCouponsAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) (kitSlAt X) (kitDlAt X)
            (𝕋).islandLabel (plusIslandZs 𝐱) l us vs e₀ hl
            (fun k' hk'' => by
              rw [hkl] at hk''
              cases hk''
              exact hat)
            (plusIslandI_Zs_sub X B V hZ')
          exact mem_plusRouteLeavesL X 𝐱 hmem he

/-- **Every expansion of a leaf with tied leg words over the kept table of the island data of the kit is a leaf
expression of the island evaluation** (`plusIslandFx_mem` at the leaf entries of `plusIsland_leafRoute`). -/
theorem plusIsland_leafFx (ws : WordProgram) (c : CExpr (plusRD X 𝐑 𝐱).signature) (hc : isLeafC (coreLeafL 𝐤) c = true)
    (htie : LeafTie ws c) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars ((plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 (routeRail X) 𝐃𝐩.keptTable) ws c = some (E, ps)) :
    ∃ i, plusIslandFx X 𝐑 𝐱 i = E :=
  plusIslandFx_mem X 𝐑 𝐱 (routeRail X) 𝐃𝐩.keptTable (coreLeafL 𝐤) (plusIsland_leafRoute X B V NT) ws c htie hc hE

include NT in
/-- **The gates of the strips have a labelling of top label `1` consistent at every lift at the coupon matrix of the
islands, and the only one** (`exists_forced_liftCons`): the coupons of a gate are natural at every lift at the matrix
of `D⁺` (`RouteIslandC.gateForced`), so also at the coupon matrix of the islands, whose coupons are those of `D⁺` or
zero (`plusMatP_keptOrZero`, a zero coupon being natural at every lift). -/
theorem plusGateLabelsAt_specP (a : Fin (plusRD X 𝐑 𝐱).letters) (Q : List (Fin (plusRD X 𝐑 𝐱).letters)) :
    PlusGateLabelsSpec X 𝐑 𝐱 (plusMatP X 𝐑 𝐱) a Q (plusGateLabelsAt X 𝐑 𝐱 (plusMatP X 𝐑 𝐱) a Q) := by
  refine plusGateLabelsAt_spec X 𝐑 𝐱 (plusMatP X 𝐑 𝐱) a Q ?_
  have hF := forcedBy_mono (good' := fun k => ∀ ρ', 𝐑𝐓.LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (plusMatP X 𝐑 𝐱) (plusTwist X 𝐑 𝐱) ρ' k) (fun k hk ρ' => by
    rcases plusMatP_keptOrZero X 𝐑 𝐱 k with he | he
    · have hk' := hk ρ'
      unfold RecordDatum.LiftNatural at hk' ⊢
      rw [he]
      exact hk'
    · exact 𝐑𝐓.liftNatural_of_eq_zero (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
        (plusMatP X 𝐑 𝐱) (plusTwist X 𝐑 𝐱) ρ' k he) _ (𝐃𝐩.gateForced a Q)
  exact exists_forced_liftCons (laws := plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
    (plusMatP X 𝐑 𝐱) (plusTwist X 𝐑 𝐱) 𝐫𝐝 (act := plusAct X 𝐑 𝐱)
    (fun t => by unfold plusAct; with_unfolding_all exact copySlotConj_apply_one _ _ t) _ hF

include NT in
/-- **The untyped letter of the dual of a decorated good letter is its dual letter** (the hypothesis `hdual` of the
keyed probe hypotheses; `hdual_of_gateLaws` at the gate laws of the island data of the kit), at every decorated
reading on the typed letters of `D⁺`. -/
theorem plusIsland_hdual (DT : DecoReading 𝐑𝐓) (hlo : DT.lo = (plusTD X 𝐑 𝐱).lo) :
    ∀ t : DecoLetter, 𝐃𝐩.good (routeUntyped X 𝐑 (DT.lo t.1)) →
      routeUntyped X 𝐑 (DT.lo (DecoLetter.dual t).1) = 𝐃𝐩.dualL (routeUntyped X 𝐑 (DT.lo t.1)) :=
  hdual_of_gateLaws (R₀ := plusRD X 𝐑 𝐱) (D := DT) (routeUntyped X 𝐑) 𝐓𝐋𝐔 𝐃𝐩.gateLaws (plusUntyped_loT X 𝐑 𝐱)
    (fun t => by rw [hlo]; exact (plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜) t.1)
    (fun y => plus_exists_lift X 𝐑 𝐱 (DT.lo y))

end SymPlGH.Paper.Section14Record
