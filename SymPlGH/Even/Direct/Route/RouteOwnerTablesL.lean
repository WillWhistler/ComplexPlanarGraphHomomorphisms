module

public import SymPlGH.Even.Direct.Route.RouteNodeTables
public import SymPlGH.Even.Direct.Route.RouteOwnerEntries
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily
public import SymPlGH.Even.Direct.Route.RouteTypedClosure
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Route.RouteTypedWordKeeps
public import SymPlGH.Even.Direct.RouteStrip.RouteStripVisit
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Route.RouteSortFrame
public import SymPlGH.Even.Direct.Route.RouteTDParts
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The tables of the owners of the route at every lift

Section 13 and Lemma 14.37. At the typed datum of the
route (`routeTD`, its typed coupons `routeCouponImage`), the recipe of every owner of the respelled terminal state of
the route satisfies the links of its tables at every lift (`routeOwner_tablesOKL`, from `tablesOKL_routeEntries`): its
table nodes have entries (`routeOwner_tableEntries`), its leaves read no rail letter (`routeOwner_leafOffRails`) and
its transports read running currents (`routeOwner_transportCur`); the genuine cups and caps and the rail passages of
the route are natural at the typed datum (`routeLiftNatural_datumCup`, `routeLiftNatural_datumCap`,
`routeTD_rot_liftNatural`), its currents have permutation one and are kept by the transports (`routeCur_perm`,
`routeCur_tr`).

The links are read at the coupon outputs at the lifts of the coupon outputs by kind of the typed datum
(`couponOutLOf`, with `couponOutLOf_spec`, `letters_couponOutLOf`), and every premise is a fact of the route: the rails
and the bank currents do not move the lifts (`routeStrand_σ`, `routeRail_tablePerm`), the closures of the charts are
untwisted (`routeClosure_untwistedR`: a closure key outputs the two rails of some strand, `routeClosure_rails`), the
entries of the table are untwisted (`routeTableSide_untwisted`), the transport label is no chart and no core label
(`routeTransport_notChart`, `routeCoreOf_transport`), the transports keep the slots of their travelling letters
(`transportKeepsS_typedCouponOut` with `routeTD_currentCounts`), and the transports of the owners run through old
words (`routeOwner_transportOld`), at whose letters the letter transports are natural (`routeTD_natural_stateTp`).
The typed letters have readers when the typed datum has its Morita lines (`readerCount_pos_of_dim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Evaluation.Frames SymPlGH.Decision.Even.Exist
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
local notation "𝔣" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝔠" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝒯𝒟" => routeTD X (routeTyping X)
set_option hygiene false in
local notation "𝒞𝒟" => routeDatumAt X (routeTyping X)
set_option hygiene false in
local notation "𝔗" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option hygiene false in
local notation "𝔍" => routeCouponImage (routeTypedCouponsOf X (routeTyping X))
  (tablePerm_dual D DL DR C X.fixed X.finite)
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id (routeLetters X).K.K)
  (fun _ => rfl)
open scoped Notation.𝒲 Notation.ℭ Notation.𝒪 Notation.𝒮

/-- **A closure key of the route outputs the two rails of a strand** (Lemma 14.37): a key at the
closure label of a chart
on the strand of a shore is the closure `[Mᵛ] → [Aᵛ, A]` of a current `M` of a bank, `A` a strand. -/
theorem routeClosure_rails (R : RouteTyping) {s : Bool} {ch : ℕ} {u v : Word}
    (h : CouponKey.occ ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) u v ∈
      (routeKeyData X R).keys (T := routeTable X R)) :
    ∃ (s' : Bool) (M : TableBank DL DR s'), u = [((routeLetters X).bankN s' M, true)] ∧
      v = [((routeTable X R).L.strand s', true), ((routeTable X R).L.strand s', false)] := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  obtain ⟨-, ht⟩ := (mem_keys_occ (routeKeyData X R)).mp h
  have hapart := (routeTable X R).islandApart ((routeTable X R).L.strand s) ch
    ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) (by simp [ReplayTable.islandLabel])
  have hold : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch) ∉ (routeTable X R).oldLabels :=
    hapart.1
  have hnd : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch) ∉
      decoderLabels (routeTable X R) := by
    intro hm
    rcases List.mem_append.mp hm with h' | h'
    · exact (hapart.2.2.2.2.2.2 false).2.1 h'
    · exact (hapart.2.2.2.2.2.2 true).2.1 h'
  unfold routeTypes at ht
  rw [ite_eq_right hold] at ht
  have ht' : (u, v) ∈ closureTypes (routeTable X R) (routeTable X R).islandLabel (routeChartTypes X R)
      ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) :=
    (List.mem_append.mp ht).resolve_left (by
      rw [RouteKeyData.extraTypes_withDecoders_of_not_mem _ hnd]
      exact List.not_mem_nil)
  unfold closureTypes at ht'
  obtain ⟨s', -, hs'⟩ := List.mem_flatMap.mp ht'
  obtain ⟨ch', -, hc'⟩ := List.mem_flatMap.mp hs'
  by_cases hl : (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s') 0 ch') =
      (routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)
  · rw [ite_eq_left hl] at hc'
    obtain ⟨tp, htp, hcl⟩ := List.mem_filterMap.mp hc'
    unfold routeChartTypes at htp
    obtain ⟨s'', -, hs''⟩ := List.mem_flatMap.mp htp
    obtain ⟨ω, hω, hωt⟩ := List.mem_filterMap.mp hs''
    by_cases hω' : EvenTableInputs.atVacuum (St := NormalState D period) (Cat := SeedCat D period) s''
        (fun M => EvenTableInputs.labelNumber
          (.chartRaw s'' M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) 0 ω = ch'
    · rw [ite_eq_left hω'] at hωt
      cases hωt
      obtain ⟨M, rfl⟩ := EvenTableInputs.mem_vacua fit s'' _ hω
      rw [closureType_chart] at hcl
      obtain ⟨hu, hv'⟩ := Prod.mk.inj (Option.some.inj hcl)
      refine ⟨s'', M, ?_, hv'.symm⟩
      rw [← hu, (routeTableInputs X).foldVacLetter_vacuum]
    · rw [ite_eq_right hω'] at hωt
      cases hωt
  · rw [ite_eq_right hl] at hc'
    exact absurd hc' List.not_mem_nil

/-- **The closures of the charts of the route are untwisted** (Section 13 and Lemma 14.37), at every closure key: it
outputs the two rails of a strand (`routeClosure_rails`), and the dual of a bank current and the rails do not move the
lifts. -/
theorem routeClosure_untwistedR (R : RouteTyping) {f : ℂ → (routeLetters X).K.K}
    {conj : (routeLetters X).K.K →+* (routeLetters X).K.K} {s : Bool} {ch : ℕ} {u v : Word}
    (h : CouponKey.occ ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0 ch)) u v ∈
      (routeKeyData X R).keys (T := routeTable X R)) :
    RouteUntwisted (κ := routeKeyData X R) (routeTD X R) (routeDatumAt X R) f conj
      (tablePerm D DL DR C X.fixed X.finite)
      ((routeDatumAt X R).tableCoupon f conj ((routeCouponsAt X R).idx _ h)) := by
  obtain ⟨s', M, rfl, rfl⟩ := routeClosure_rails X R h
  have hNo : (routeLetters X).bankN s' M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s' M
  refine routeUntwisted_idx (routeCouponsAt X R) h ?_ ?_
  · intro a ha
    change a ∈ [((routeLetters X).bankN s' M, true)] at ha
    rw [List.mem_singleton] at ha
    subst ha
    rw [routeLifted_σ_lo (routeNames_old X R _ hNo),
      show ((routeLetters X).bankN s' M, true) =
        (((routeLetters X).bankN s' M, false).1, !((routeLetters X).bankN s' M, false).2) from rfl,
      tablePerm_dual, EvenTableLetters.tablePerm_bank X.fixed X.finite s' _ ⟨M, rfl⟩, inv_one]
  · intro a ha
    change a ∈ [((routeTable X R).L.strand s', true), ((routeTable X R).L.strand s', false)] at ha
    rcases List.mem_pair.mp ha with rfl | rfl
    · exact routeStrand_σ X R s' true
    · exact routeStrand_σ X R s' false

/-- **The transport label of the route is no chart** (Section 14). -/
theorem routeTransport_notChart (R : RouteTyping) (s : Bool) :
    (routeTable X R).transportLabel ∉ (routeTable X R).charts s :=
  fun h => ((routeTable X R).chartsApart s _ h).2.2.2.2.2 rfl

/-- **The transport label of the route is no label of an island core** (Lemma 14.37). -/
theorem routeCoreOf_transport (R : RouteTyping) :
    routeCoreOf (routeTable X R) (routeTable X R).islandLabel (routeTable X R).transportLabel = none := by
  rcases h : routeCoreOf (routeTable X R) (routeTable X R).islandLabel (routeTable X R).transportLabel with _ | k
  · rfl
  · exfalso
    have hl := routeCoreOf_label h
    have hne : ∀ a ch, ∀ l ∈ [(routeTable X R).islandUnit a, (routeTable X R).islandDup a,
        (routeTable X R).islandStrip a, (routeTable X R).islandLeaf a, (routeTable X R).islandClose a ch],
        (routeTable X R).transportLabel ≠ l := fun a ch l hm e => ((routeTable X R).islandApart a ch l hm).2.2.2.2.1
          e.symm
    cases k with
    | cl s ch => exact hne ((routeTable X R).L.strand s) ch _ (by simp [coreLabel, ReplayTable.islandLabel]) hl
    | cu s => exact hne ((routeTable X R).L.strand s) 0 _ (by simp [coreLabel, ReplayTable.islandLabel]) hl
    | dp s => exact hne ((routeTable X R).L.strand s) 0 _ (by simp [coreLabel, ReplayTable.islandLabel]) hl
    | sl s => exact hne ((routeTable X R).L.strand s) 0 _ (by simp [coreLabel, ReplayTable.islandLabel]) hl
    | dl s => exact hne ((routeTable X R).L.strand s) 0 _ (by simp [coreLabel, ReplayTable.islandLabel]) hl

/-- **A transport of an owner of the respelled terminal state of the route runs through an old word** (Section 14): the
input word of a transport node is an old word, then the current. -/
theorem routeOwner_transportOld {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) {v : MacroVertex}
    (hv : v ∈ (respellState p).1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) :
    ∀ x ∈ CExpr.tableNodesT (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
      ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r),
      x.1 = (routeTable X (routeTyping X)).transportLabel → ∀ (Y : Word) (N : ℕ),
      portWordAt ((routeDeco X p).words (respellState p)) x.2.1 = Y ++ [(N, false)] →
        ∀ y ∈ Y, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  intro x hx htl Y N hw
  obtain ⟨c, hc, -, e1, e2, -⟩ := routeOwner_tableNode X hv hr hx
  rw [e1] at htl
  rw [e2] at hw
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  obtain ⟨Xw, M, hXw, -, hs, -⟩ := (typed'.2.2.2 v hv r hr c hc).1 htl
  rw [hs] at hw
  have := (List.append_inj' hw rfl).1
  rw [← this]
  exact hXw

/-- **The typed letters of the route have readers** when the typed datum has its Morita lines: every typed letter has
positive dimension. -/
theorem routeTD_readerCount_pos (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X))) :
    ∀ a, 0 < ((𝒯𝒟).datum 𝔣 𝔠).readerCount a :=
  fun a => readerCount_pos_of_dim (routeTD_laws X (routeTyping X)) M a
    (routeTD_dim_pos X (routeTyping X) (nameOf a))

/-- **The tables of the owners of the respelled terminal state of the route satisfy their links at every lift**
(Section 13 and Lemma 14.37): the premise `htabs` of `routeLive_vertices` and
`compatZ_route` at the lifted letters of the typed datum of the route, with the lifted tables `liftTabC`, `liftTabF`
of the typed coupons of the route, at the coupon outputs at the lifts of the coupon outputs by kind of the typed
datum. -/
theorem routeOwner_tablesOKL {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (letterCup : ∀ a : Letter, OExpr ((𝒞𝒟).datum 𝔣 𝔠).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)]) {d : ℕ} :
    ∀ v ∈ (respellState p).1.2.2, ∀ recipe, v.1 = .inr recipe →
      LiftedLetters.TablesOKL (routeEx X) 𝒲 letterCup (d := d)
        ((𝔗).liftTabC 𝔍 (routeTD_laws X (routeTyping X))
          (routeTD_readerCount_lifted X (routeTyping X) 𝔣 𝔠 (routePerm X))
          (routeEx X) 𝒲 (fun _ => false) (typedCouponOut (𝒯𝒟) 𝔣 𝔠 (routeTD_readerCount_pos X M))
          (typedCarries (𝒯𝒟) 𝔣 𝔠 (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))))
        ((𝔗).liftTabF 𝔍 (routeTD_laws X (routeTyping X))
          (routeTD_readerCount_lifted X (routeTyping X) 𝔣 𝔠 (routePerm X))
          (routeEx X) 𝒲 (couponOutLOf (𝔗) ((𝒞𝒟).datum 𝔣 𝔠).readerCount
            (routeTD_readerCount_lifted X (routeTyping X) 𝔣 𝔠 (routePerm X)) (routeUntyped X (routeTyping X))
            (fun b => (routeUntyped_readerCount X (routeTyping X) 𝔣 𝔠 b).symm) 𝔍
            (typedCouponOut (𝒯𝒟) 𝔣 𝔠 (routeTD_readerCount_pos X M))))
        𝒪 𝒮 (ℭ recipe) := fun _v hv recipe hr =>
  tablesOKL_routeEntries (I := 𝔍) (laws := routeTD_laws X (routeTyping X)) (rotIdx := routeRotIdx X (routeTyping X))
    (B := fun _ => 1) (clU := fun _ _ _ _ h => routeClosure_untwistedR X (routeTyping X) h) (cur := RouteCurTD X)
    (m₀ := routeM₀ X) (d := d)
    (routeCouponsAt X (routeTyping X)) rfl (routeTD_readerCount_pos X M) (routeTD_rangeSection X (routeTyping X))
    (routeLetters X).conj_emb
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X))
    (fun sh => (routeStrand_names X (routeTyping X) sh).1) rfl
    (routeLiftNatural_datumCup (tablePerm_dual D DL DR C X.fixed X.finite) rfl
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)))
    (routeLiftNatural_datumCap (tablePerm_dual D DL DR C X.fixed X.finite) rfl
      (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)))
    (routeTD_rot_liftNatural X (routeTyping X) rfl (routeDatum_rangeSection X (routeTyping X))
      (routeTD_rangeSection X (routeTyping X)))
    (routeNames_nodup X (routeTyping X)) (routeLine X (routeTyping X))
    ((𝒞𝒟).lo ((routeTable X (routeTyping X)).L.host, false)) (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeRail_tablePerm X (routeTyping X)) (fun sh => routeStrand_σ X (routeTyping X) sh true)
    (routeTable X (routeTyping X)).islandLabel (routeChartAt X (routeTyping X) 𝔣 𝔠) (routeRail X)
    (routeTable X (routeTyping X)).transportLabel (routeStripAt X (routeTyping X) 𝔣 𝔠)
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
    (routeTransport_notChart X (routeTyping X)) (routeCoreOf_transport X (routeTyping X))
    (routeTableSide_untwisted X)
    (transportKeepsS_typedCouponOut (𝒯𝒟) (routeCouponsAt X (routeTyping X)) (routePerm X)
      (routeTypedCouponsOf X (routeTyping X)) 𝔣 𝔠 (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X))
      (routeM₀_mem X) (routeTD_readerCount_pos X M) (routeTD_currentCounts X (routeTyping X) 𝔣 𝔠 (routeM₀_mem X)))
    (Q := fun x => x.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (fun x hx N => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X))
      (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx N)
    (routeTD_readerCount_lifted X (routeTyping X) 𝔣 𝔠 (routePerm X))
    (fun ρ k g tu htu => couponOutLOf_spec (𝔗) ((𝒞𝒟).datum 𝔣 𝔠).readerCount
      (routeTD_readerCount_lifted X (routeTyping X) 𝔣 𝔠 (routePerm X)) (routeUntyped X (routeTyping X))
      (fun b => (routeUntyped_readerCount X (routeTyping X) 𝔣 𝔠 b).symm) 𝔍
      (typedCouponOut (𝒯𝒟) 𝔣 𝔠 (routeTD_readerCount_pos X M))
      (routeUntyped_lo X (routeTyping X) 𝔣 𝔠 (routePerm X))
      (typedCouponOut_letters (𝒯𝒟) 𝔣 𝔠 (routeTD_readerCount_pos X M)) ρ k g tu htu)
    (fun ρ k g tu htu => letters_couponOutLOf (𝔗) ((𝒞𝒟).datum 𝔣 𝔠).readerCount
      (routeTD_readerCount_lifted X (routeTyping X) 𝔣 𝔠 (routePerm X)) (routeUntyped X (routeTyping X))
      (fun b => (routeUntyped_readerCount X (routeTyping X) 𝔣 𝔠 b).symm) 𝔍
      (typedCouponOut (𝒯𝒟) 𝔣 𝔠 (routeTD_readerCount_pos X M))
      (routeUntyped_lo X (routeTyping X) 𝔣 𝔠 (routePerm X))
      (typedCouponOut_letters (𝒯𝒟) 𝔣 𝔠 (routeTD_readerCount_pos X M)) ρ k g tu htu)
    𝒲 letterCup (ℭ recipe) (routeOwner_tableEntries X hT hprobes typed hv hr)
    (routeOwner_leafOffRails X hT typed hv hr) (routeOwner_transportCur X hT typed hv hr)
    (routeOwner_transportOld X hT typed hv hr)

end Route

end SymPlGH.Record.Direct
