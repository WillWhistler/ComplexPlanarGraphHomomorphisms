module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals

/-!
# The words of the entries of the island table of `D⁺` at the kit (Section 14.10, Lemma 14.37)

The entries of the table of the island data of `D⁺` at the kit (`plusIslandTableI`) are determined by the datum words
of their words (`plusIslandI_datumWords`): the read crossings and the transports of `D⁺` and the closures of the bank
wires sit at words of letters of the names (`plusTableT_names`), and the entries of the island cores of the route at
words determined by their datum words (`RouteCoupons.coreAt_words`). The only entry on the empty words is the identity
(`plusIslandI_closed`): there is none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open SymPlGH.Decision.Even.Exist

namespace EvenDatumCore'

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → K') {L : PlanarCounting.Statement.ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K)

/-- **An expression of the datum read in the datum with further coupons is untwisted** exactly when it is. -/
theorem untwisted_oldExpr {H : Type} [Group H] (σ : Fin (2 * names.length) → H)
    {u v : List (Fin (2 * names.length))} (x : OExpr (C.datum f conj).signature u v) :
    Expr.Untwisted σ (oldExpr C ks words table f conj x) ↔ Expr.Untwisted σ x :=
  untwisted_mapSig σ _ _ _ x

end EvenDatumCore'

section Cups

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V}

/-- The genuine cups are untwisted, at a letter of the names. -/
theorem routeUntwisted_cupN (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (2 * κ.names.length)) :
    RouteUntwisted TD C f conj s (datumCup (C.datum f conj) b) :=
  routeUntwisted_cup mate b

/-- The genuine caps are untwisted, at a letter of the names. -/
theorem routeUntwisted_capN (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (2 * κ.names.length)) :
    RouteUntwisted TD C f conj s (datumCap (C.datum f conj) b) :=
  routeUntwisted_cap mate b

end Cups

/-! ## The words of the table of `D⁺` -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The entries of the table of `D⁺` sit at words of letters of the names**: a read crossing on a word of old
letters and a colour, a transport of a bank current through a word of old letters. -/
theorem plusTableT_names {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableT X R ex l u v = some e) :
    (∀ y ∈ u, y.1 ∈ (routeKeyData X R).names) ∧ ∀ y ∈ v, y.1 ∈ (routeKeyData X R).names := by
  unfold plusTableT at he
  split_ifs at he with hl
  cases hc : crossTable X R ex u v with
  | some e₀ =>
      have hs : ∃ s, crossTableS X R ex s u v = some e₀ := by
        unfold crossTable at hc
        cases h0 : crossTableS X R ex false u v with
        | some e₁ =>
            rw [h0] at hc
            exact ⟨false, h0.trans hc⟩
        | none =>
            rw [h0] at hc
            exact ⟨true, hc⟩
      obtain ⟨s, hs⟩ := hs
      obtain ⟨Y, rfl, rfl, hY, -⟩ := crossTableS_shape X R ex hs
      have hc : (colourAt X R s false).1 ∈ (routeKeyData X R).names := (routeStrand_names X R s).1
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact routeNames_old X R _ (hY y hy)
        · rw [List.mem_singleton.mp hy]
          exact hc
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hc
        · exact routeNames_old X R _ (hY y hy)
  | none =>
      rw [hc] at he
      simp only [Option.orElse_none] at he
      obtain ⟨Y, N, rfl, rfl, hg, -⟩ := transportTableAt_guard _ _ _ _ _ _ _ he
      have hcur : ∀ Y₂ : Word, (∃ Y₁, Y = Y₁ ++ Y₂) →
          trW (routeTr (routeKeyData X R)) Y₂ N ∈ (routeKeyData X R).names := by
        rintro Y₂ ⟨Y₁, hY⟩
        have h := RouteKeyData.isCurrent_of_transportRail (hg.2 Y₁ Y₂ hY)
        have hb : trW (routeTr (routeKeyData X R)) Y₂ N ∈ (routeLetters X).bankLetterList := of_decide_eq_true h
        exact routeNames_old X R _ (routeBankLetter_old X R hb)
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact routeNames_old X R _ (hg.1 y hy)
        · rw [List.mem_singleton.mp hy]
          exact hcur [] ⟨Y, (List.append_nil Y).symm⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hcur Y ⟨[], rfl⟩
        · exact routeNames_old X R _ (hg.1 y hy)

end Route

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
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- The closures of the bank wires sit at words of letters of the names. -/
theorem kitClose_names (s : Bool) (b : ℕ) :
    (∀ y ∈ B.wl b, y.1 ∈ (routeKeyData X 𝐑).names) ∧
      ∀ y ∈ [colourAt X 𝐑 s true, colourAt X 𝐑 s false], y.1 ∈ (routeKeyData X 𝐑).names :=
  ⟨fun y hy => routeNames_old X 𝐑 _ (B.old b y hy), fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact (routeStrand_names X 𝐑 s).1⟩

/-- **The only entry of the table of the island data of `D⁺` on the empty words is the identity**: there is none. -/
theorem plusIslandI_closed : ∀ (l : ℕ) (e' : OExpr (plusRD X 𝐑 𝐱).signature
    (([] : Word).map (plusLo X 𝐑 𝐱)) (([] : Word).map (plusLo X 𝐑 𝐱))),
    plusIslandTableI X B V l [] [] = some e' → e' = SymPlGH.Evaluation.Odd.Record.Expr.id [] := by
  intro l e' he
  exfalso
  by_cases hl : l = plusTrLabel X 𝐑
  · subst hl
    rw [plusIslandTableI, plusEvalTableT_tr] at he
    unfold plusTableT at he
    rw [ite_eq_left rfl] at he
    cases hc : crossTable X 𝐑 𝐱 [] [] with
    | some e₀ =>
        unfold crossTable at hc
        cases h0 : crossTableS X 𝐑 𝐱 false [] [] with
        | some e₁ =>
            obtain ⟨Y, hY, -⟩ := crossTableS_shape X 𝐑 𝐱 h0
            exact absurd hY (by simp)
        | none =>
            rw [h0] at hc
            obtain ⟨Y, hY, -⟩ := crossTableS_shape X 𝐑 𝐱 hc
            exact absurd hY (by simp)
    | none =>
        rw [hc] at he
        simp only [Option.orElse_none] at he
        obtain ⟨Y, N, hY, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ he
        exact absurd hY (by simp)
  · rw [plusIslandTableI, plusEvalTableT_ne X 𝐑 𝐱 _ hl] at he
    rcases kitIslandTableI_cases X B V he with ⟨s, b, -, -, hw⟩ | ⟨k, e₀, -, -, hat, -⟩
    · exact absurd (congrArg Prod.snd hw) (by simp)
    · cases k with
      | cu sh => simp [RouteCoupons.coreAt] at hat
      | dp sh => simp [RouteCoupons.coreAt, enlargedLegWord] at hat
      | cl sh ch => simp [RouteCoupons.coreAt, RouteCoupons.clAtOf] at hat
      | sl sh => simp [RouteCoupons.coreAt, enlargedLegWord] at hat
      | dl sh => simp [RouteCoupons.coreAt] at hat

/-- **Two entries of the table of the island data of `D⁺` at one label on words of equal datum words agree**, with
their words. -/
theorem plusIslandI_datumWords : ∀ (l : ℕ) (us vs us₂ vs₂ : Word)
    (e₁ : OExpr (plusRD X 𝐑 𝐱).signature (us.map (plusLo X 𝐑 𝐱)) (vs.map (plusLo X 𝐑 𝐱)))
    (e₂ : OExpr (plusRD X 𝐑 𝐱).signature (us₂.map (plusLo X 𝐑 𝐱)) (vs₂.map (plusLo X 𝐑 𝐱))),
    plusIslandTableI X B V l us vs = some e₁ → plusIslandTableI X B V l us₂ vs₂ = some e₂ →
      us.map (plusLo X 𝐑 𝐱) = us₂.map (plusLo X 𝐑 𝐱) → vs.map (plusLo X 𝐑 𝐱) = vs₂.map (plusLo X 𝐑 𝐱) →
        (⟨_, _, e₁⟩ : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v) = ⟨_, _, e₂⟩ := by
  intro l us vs us₂ vs₂ e₁ e₂ he₁ he₂ hu hv
  suffices h : us = us₂ ∧ vs = vs₂ by
    obtain ⟨rfl, rfl⟩ := h
    rw [he₁] at he₂
    cases he₂
    rfl
  by_cases hl : l = plusTrLabel X 𝐑
  · subst hl
    rw [plusIslandTableI, plusEvalTableT_tr] at he₁ he₂
    obtain ⟨hu₁, hv₁⟩ := plusTableT_names X 𝐑 𝐱 he₁
    obtain ⟨hu₂, hv₂⟩ := plusTableT_names X 𝐑 𝐱 he₂
    exact ⟨map_lo_injOn (plusCore X 𝐑 𝐱) hu₁ hu₂ hu, map_lo_injOn (plusCore X 𝐑 𝐱) hv₁ hv₂ hv⟩
  rw [plusIslandTableI, plusEvalTableT_ne X 𝐑 𝐱 _ hl] at he₁ he₂
  rcases kitIslandTableI_cases X B V he₁ with ⟨s, b, hb, rfl, hw⟩ | ⟨k, e₀, hk, hnot, hat, -⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    rcases kitIslandTableI_cases X B V he₂ with ⟨s', b', -, -, hw'⟩ | ⟨k', e₀', hk', hnot', -, -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw'
      exact ⟨map_lo_injOn (plusCore X 𝐑 𝐱) (kitClose_names X B s b).1 (kitClose_names X B s' b').1 hu,
        map_lo_injOn (plusCore X 𝐑 𝐱) (kitClose_names X B s b).2 (kitClose_names X B s' b').2 hv⟩
    · rw [kitCloseLabel_coreOf X B V s hb] at hk'
      cases hk'
      exact absurd rfl (hnot' _ _)
  · rcases kitIslandTableI_cases X B V he₂ with ⟨s', b', hb', rfl, -⟩ | ⟨k', e₀', hk', -, hat', -⟩
    · rw [kitCloseLabel_coreOf X B V s' hb'] at hk
      cases hk
      exact absurd rfl (hnot _ _)
    · rw [hk] at hk'
      cases hk'
      have hu' : us.map (routeDatumAt X 𝐑).lo = us₂.map (routeDatumAt X 𝐑).lo := by
        rw [routeLo_eq_plusLo X 𝐑 𝐱]
        exact hu
      have hv' : vs.map (routeDatumAt X 𝐑).lo = vs₂.map (routeDatumAt X 𝐑).lo := by
        rw [routeLo_eq_plusLo X 𝐑 𝐱]
        exact hv
      have hold : ∀ x ∈ (𝕋).oldLetters, x ∈ (routeKeyData X 𝐑).names := routeNames_old X 𝐑
      exact RouteCoupons.coreAt_words (routeCouponsAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) hold
        (routeClosure_names X 𝐑) hat hat' hu' hv'

/-- The permutations of the lifts of the datum letters of `D⁺` are those of the route. -/
theorem plusSigma_eq_route :
    (routeLifted (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X)).σ = (routeLifted (routeTD X 𝐑) 𝐟 𝐜 (routePerm X)).σ := by
  funext a
  show routePerm X (untypedLetter a) = routePerm X (untypedLetter a)
  rfl

/-- The law of the coupons of the route untwisted in `D⁺`. -/
abbrev plusOldUntw : Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature.coupons → Prop := fun k =>
  RouteUntwisted (plusTD X 𝐑 𝐱) (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routePerm X)
    (EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱) (plusWords 𝕋 (routeKeyData X 𝐑))
      (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 k)

/-- **Every entry of the table of the route is untwisted read in `D⁺`**, as a forced expression. -/
theorem routeTableSide_untwOld (l : ℕ) (u v : Word)
    (e : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo))
    (he : (routeTableSide X).table l u v = some e) : ForcedRBy (plusOldUntw X B V) e := by
  rw [routeTableSide_table] at he
  refine (routeCouponsAt X 𝐑).routeCoreTable_forcedRBy_cur 𝐟 𝐜 (routeNames_nodup X 𝐑) (routeRail X)
    (𝕋).transportLabel (routeStripAt X 𝐑 𝐟 𝐜) (routeChartAt X 𝐑 𝐟 𝐜) (good := plusOldUntw X B V)
    (fun b => ?_) (fun b => ?_) (fun sh z => ?_) (fun j hj => ?_) (fun j j' hj hj' hjj => ?_)
    (fun sh ch u v h hv => ?_) (fun x hx M hM => ?_) (fun sh u v e h => by cases h) (fun l' u v e h => by cases h)
    l u v e he
  · exact (congrArg (RouteUntwisted (plusTD X 𝐑 𝐱) (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routePerm X))
      (plusOldSig_datumCup X B V b)).mpr (routeUntwisted_cupN (tablePerm_dual D DL DR C X.fixed X.finite) b)
  · exact (congrArg (RouteUntwisted (plusTD X 𝐑 𝐱) (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routePerm X))
      (plusOldSig_datumCap X B V b)).mpr (routeUntwisted_capN (tablePerm_dual D DL DR C X.fixed X.finite) b)
  · show RouteUntwisted _ _ _ _ _ _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusOld_untwisted X 𝐑 𝐱 _ (routeUntwisted_rail (route_rot_in X 𝐑 sh) (route_rot_out X 𝐑 sh)
      (routeStrand_σ X 𝐑 sh true) z)
  · show RouteUntwisted _ _ _ _ _ _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusOld_untwisted X 𝐑 𝐱 _ (routeUntwisted_one (routeCouponsAt X 𝐑) (routeNames_nodup X 𝐑)
      (routeRail_tablePerm X 𝐑) j hj)
  · show RouteUntwisted _ _ _ _ _ _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusOld_untwisted X 𝐑 𝐱 _ (routeUntwisted_dup (routeCouponsAt X 𝐑) (routeNames_nodup X 𝐑)
      (routeRail_tablePerm X 𝐑) j j' hj hj' hjj)
  · show RouteUntwisted _ _ _ _ _ _
    rw [EvenDatumCore'.oldSig_tableCoupon]
    exact plusOld_untwisted X 𝐑 𝐱 _ (routeClosure_untwisted X 𝐑 h hv)
  · show RouteUntwisted _ _ _ _ _ _
    rw [RouteCoupons.tp, EvenDatumCore'.oldSig_tableCoupon]
    exact plusOld_untwisted X 𝐑 𝐱 _ (routeTp_untwisted X 𝐑 x M hM)

/-- **The closure of the chart of the vacuum of a bank wire of the dual string is untwisted** at the lifts of `D⁺`. -/
theorem kitClose_untwisted (s : Bool) (b : ℕ) (hb : b ∈ V.banks s)
    (h : closureKey X B V s b false ∈ plusKeysAt X 𝐑 𝐱) :
    RouteUntwisted (plusTD X 𝐑 𝐱) (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routePerm X)
      (keyCoupon X 𝐑 𝐱 (closureKey X B V s b false) h) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  obtain ⟨M, hM⟩ := EvenTableInputs.mem_vacua (St := NormalState D period) (Cat := SeedCat D period) fit s
    (V.vacOf b) (V.bankVac s b hb)
  have hw : B.wl b = [((routeLetters X).bankN s M, true)] := by
    rw [V.bankWord s b hb, hM, routeExtraction_vacLetter X s M]
  have key : closureKey X B V s b false = .tab (kitCloseLabel X B V s b) [((routeLetters X).bankN s M, true)]
      [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] false := by
    rw [closureKey_eq, hw]
  have h' := key ▸ h
  have e : keyCoupon X (routeTyping X) (kitExtra X B V) (closureKey X B V s b false) h =
      keyCoupon X (routeTyping X) (kitExtra X B V) _ h' := by
    congr 1
  rw [e]
  exact plusUntwisted_tabClose X 𝐑 𝐱 s M h'

/-- **Every entry of the table of the island data of `D⁺` off the transport label is untwisted at the lifts of `D⁺`
coupon by coupon**: the closures of the bank wires (`kitClose_untwisted`), and the entries of the route read in
`D⁺`. -/
theorem plusIslandI_untwForced : ∀ (l : ℕ) (u v : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))),
    l ≠ plusTrLabel X 𝐑 → plusIslandTableI X B V l u v = some e' →
      ForcedRBy (RouteUntwisted (plusTD X 𝐑 𝐱) (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routePerm X)) e' := by
  intro l u v e' hl he
  rw [plusIslandTableI, plusEvalTableT_ne X 𝐑 𝐱 _ hl] at he
  exact kitIslandTableI_forcedRBy X B V _ (fun s b hb h => kitClose_untwisted X B V s b hb h)
    (routeTableSide_untwOld X B V) he

/-- **Every entry of the table of the island data of `D⁺` off the transport label is untwisted** at the lifts of
`D⁺`. -/
theorem plusIslandI_untwisted : ∀ (l : ℕ) (u v : Word)
    (e' : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))),
    l ≠ plusTrLabel X 𝐑 → plusIslandTableI X B V l u v = some e' →
      Expr.Untwisted (routeLiftedU (plusTD X 𝐑 𝐱) 𝐟 𝐜 (routePerm X) (plusCore X 𝐑 𝐱)).σ e' := fun l u v e' hl he =>
  untwisted_of_forcedRBy (good := RouteUntwisted (plusTD X 𝐑 𝐱) (plusCore X 𝐑 𝐱) 𝐟 𝐜 (routePerm X)) (fun _ h => h) e'
    (plusIslandI_untwForced X B V l u v e' hl he)

end Kit

end SymPlGH.Paper.Section14Record
