module

public import SymPlGH.Even.Direct.Even.EvenTableSideRoute
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteTypedLift
public import SymPlGH.Even.Direct.Route.RouteActual
public import SymPlGH.Even.Direct.Table.TableFoldedExtraction
public import SymPlGH.Even.Direct.Route.RouteTypingAt
public import SymPlGH.Even.Direct.TerminalRespell
public import SymPlGH.Even.Direct.TerminalCoupons
public import SymPlGH.Even.Direct.FreshPieces
public import SymPlGH.Even.Direct.Replay.ReplayRespellTyped
public import SymPlGH.Even.Direct.Route.RouteSelections

/-!
# The table side of the even record route at the route

Section 14 and Lemmas 14.34 and 14.37.

The typing of the route (`routeTyping`) is the typing at the table with the further labels and types of the key data
of the route. The table side of the route (`routeTableSide`) is `EvenTableSide.ofRoute` at the letters, the replay
table, the key data, the datum and the coupons of the route, with the entrance coupons of the seed (`routeEnt`) and the
folded extraction of the table. At a terminal state typed at the typing of the route every node is represented by its
expression (`routeTableSide_reps`), and so is every node of the respelled state (`routeTableSide_reps_respell`): the
occurrences are typed over the node tables with the island cores (`RouteCoupons.routeCoreTyped_of_routeTyped`), the
transports run through the letter transports of the route (`routeShaped_routeTr`), the owners hold no chart
(`chartTyped_of_shaped`), and the fresh outputs are read on pieces of one letter
(`FreshPiecesAt.freshPiecesOne_drawing`). The respelled state is route-typed (`MacroState.routeTyped_respell`), and the
recipe datum of the route, the terminal datum of the respelled state (`routeRecipeDatum`), holds its laws
(`routeTableSide_datumLaws`, `routeTableSide_recipeDatumExists`), the occurrences being datum coupons that carry no
position (`RouteCoupons.routeCarries_occOf`) and the strips of list `1` the island strips (`routeStripL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The respelled state -/

section Respell

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Every coupon of the respelled state is a coupon of the state** (Lemma 14.34): a coupon node with the words of its
ports, an owner coupon with its label on copies of its words. -/
theorem macroTypedCoupons_respell {p : MacroState} (wf : p.1.WellFormed) :
    ∀ c ∈ macroTypedCoupons (respellState p).1, c ∈ macroTypedCoupons p.1 := by
  intro c hc
  unfold macroTypedCoupons at hc
  obtain ⟨v', hv', hcv⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, hv, -, hrel⟩ := exists_rel_of_mem_right (respellState_nodes p wf.recipes) v' hv'
  rcases hrel with ⟨l, hl, rfl⟩ | ⟨r, r', hr, hr', -, -⟩
  · have hmw : macroWord (respellState p).1 = macroWord p.1 := funext (respellState_macroWord p wf.addresses)
    simp only [hl, hmw, List.mem_singleton] at hcv
    subst hcv
    exact mem_macroTypedCoupons_node hv hl
  · simp only [hr', List.mem_map] at hcv
    obtain ⟨c', hc', rfl⟩ := hcv
    obtain ⟨v₀, hv₀, r₀, hr₀, c₀, hc₀, e1, e2, e3, -, -⟩ := respell_triple wf.recipes hv' hr' hc'
    rw [e1, e2.word, e3.word]
    exact mem_macroTypedCoupons_recipe hv₀ hr₀ hc₀

/-- **The respelled state is route-typed** (Section 14 and Lemmas 14.34 and 14.37): its coupons are
coupons of the state,
its
owners are typed on the same words, and its list-`1` coupons are those of the state on copies of their words, the
first and the last piece of a copy being copies of the first and the last piece. -/
theorem MacroState.routeTyped_respell (R : RouteTyping) {p : MacroState} (wf : p.1.WellFormed)
    (h : p.RouteTyped T R) : (respellState p).RouteTyped T R := by
  refine ⟨fun c hc hl => h.1 c (macroTypedCoupons_respell wf c hc) hl,
    fun c hc hl => h.2.1 c (macroTypedCoupons_respell wf c hc) hl,
    respellState_ownersTyped p wf.recipes wf.addresses h.2.2.1, ?_⟩
  intro v' hv' r' hr' c' hc'
  obtain ⟨v, hv, r, hr, c, hc, e1, e2, e3, hlt, hlt'⟩ := respell_triple wf.recipes hv' hr' hc'
  obtain ⟨htr, hcp, hst, hisl, hhead, hchart, hcorner⟩ := h.2.2.2 v hv r hr c hc
  rw [e2.word, e3.word, e1]
  refine ⟨htr, hcp, hst, hisl, fun e => ?_, hchart, hcorner⟩
  obtain ⟨⟨c₀, rest, hsp, hlen⟩, init, cl, hspl, hlenl⟩ := hhead e
  have hcopy := spinePieces_copyRel e3 hlt hlt'
  rw [hsp] at hcopy
  obtain ⟨c₀', rest', h0, -, hsp'⟩ := List.forall₂_cons_left_iff.mp hcopy
  exact ⟨⟨c₀', rest', hsp', by rw [h0.word]; exact hlen⟩,
    lastPiece_copyRel e2 (addresses_lt _ r (wf.recipes v hv r hr) _ (recipeTriples_addresses r c hc).1) hspl hlenl⟩

/-- **At a terminal state the owners hold no chart** (Lemma 14.37): a coupon node is old, and an
owner coupon is no chart
at a shaped state; so the charts sit at any listed types. -/
theorem chartTyped_of_shaped {p : MacroState} (oldNodes : ∀ v ∈ p.1.2.2, T.RecordNode p.1 v) {transportLabel : ℕ}
    {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop}
    {coreShape : ℕ → Word × Word → Prop} {cur : ℕ → Prop}
    (h : p.ListOneShaped T transportLabel tr rail stripShape coreShape cur) (types : ℕ → List (Word × Word)) :
    ∀ c ∈ macroTypedCoupons p.1, ∀ s, c.1 ∈ T.charts s → c.2 ∈ types c.1 := by
  intro c hc s hch
  exfalso
  unfold macroTypedCoupons at hc
  obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
  rcases oldNodes v hv with ⟨l, hold, hvl⟩ | ⟨recipe, hr, -, -⟩
  · simp only [hvl, List.mem_singleton] at hcv
    subst hcv
    exact (T.chartsApart s _ hch).1 hold
  · simp only [hr, List.mem_map] at hcv
    obtain ⟨c', hc', rfl⟩ := hcv
    obtain ⟨-, -, -, -, -, nochart, -⟩ := h v hv recipe hr c' hc'
    exact nochart s hch

/-- **The coupon nodes of a terminal state are neither the host passage nor a strip**: they are old. -/
theorem kinds_of_recordNodes {p : MacroState} (oldNodes : ∀ v ∈ p.1.2.2, T.RecordNode p.1 v) :
    ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true) := by
  intro v hv l hl
  rcases oldNodes v hv with ⟨l', hold, hvl⟩ | ⟨recipe, hr, -, -⟩
  · rw [hvl] at hl
    cases hl
    rintro (e | e | e)
    · exact T.hostPassApart.1 (e ▸ hold)
    · exact (T.stripDistinct.2 false).2.2.2 (e ▸ hold)
    · exact (T.stripDistinct.2 true).2.2.2 (e ▸ hold)
  · rw [hr] at hl
    cases hl

end Respell

/-! ## The occurrences carry no position -/

section Occurrences

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **An occurrence at a listed type is a datum coupon on the letters of its words that carries no position**
(Lemmas 14.24 and 14.34): the hypothesis `hocc` of `occ_of_typed` over the carrying coupons of the route. -/
theorem routeCarries_occOf (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (transportLabel : ℕ)
    (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))) :
    ∀ l u v, (l ∈ T.oldLabels ∨ l ∈ κ.extraLabels) → (u, v) ∈ routeTypes T κ.couponType κ.extraTypes l →
      ∃ k, (H.routeNodeTables f conj transportLabel coreOf).occOf l u v = some k ∧
        (C.datum f conj).signature.input k = u.map (C.routeExpansion f conj rail table).letterOf ∧
        (C.datum f conj).signature.output k = v.map (C.routeExpansion f conj rail table).letterOf ∧
        H.routeCarries f conj k = false := by
  intro l u v hl ht
  have hm : CouponKey.occ l u v ∈ κ.keys (T := T) := (mem_keys_occ κ).mpr ⟨hl, ht⟩
  obtain ⟨k, hk, hin, hout, -⟩ := H.occ_rep f conj hf transportLabel coreOf hl ht
  have hk' : (H.routeNodeTables f conj transportLabel coreOf).occOf l u v =
      some (C.tableCoupon f conj (H.idx _ hm)) := by
    change ((routeCatalogue κ (T := T)).occOf l u v).map _ = _
    rw [(routeCatalogue κ (T := T)).occOf_of_mem hm]
    rfl
  rw [hk'] at hk
  cases hk
  refine ⟨_, hk', hin, hout, ?_⟩
  rw [routeCarries_table, H.idxKey_idx]
  rfl

end RouteCoupons

end Occurrences

/-! ## The table side at the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The typing of the route before the further labels: the old labels at their own types. -/
def routeTyping₀ : RouteTyping :=
  (routeTableInputs X).routeTypingBase [] (fun _ => []) (routeRail X) routeStripShape (routeRail_bankLetter X)

/-- **The typing of the route** (Section 14 and Lemmas 14.34 and 14.37): the typing at the table with the further
labels and types of the key data of the route (the decoders and the closures of the charts), the rails of the route and
no strip shape. -/
def routeTyping : RouteTyping :=
  (routeTableInputs X).routeTypingAt (route_fd X) (routeKeyData X (routeTyping₀ X)).extraLabels
    (routeKeyData X (routeTyping₀ X)).extraTypes (routeRail X) routeStripShape (routeRail_bankLetter X)

/-- The block entries of the entrance coupons of the seed of the route. -/
def routeEntBlock : ℕ → ℕ → D.presentation.field.K := Classical.choose (routeInputs_spec X (routeTyping X)).2

/-- The field entries of the entrance coupons of the seed of the route. -/
def routeEntField : Bool → ℕ → ℕ → D.presentation.field.K :=
  Classical.choose (Classical.choose_spec (routeInputs_spec X (routeTyping X)).2)

/-- **The entrance coupons of the seed of the route** (Lemmas 14.20 and 14.13): those of the typed entrance input of the
table of the route. -/
def routeEnt : EntranceCoupons (routeTable X (routeTyping X)) (routeLetters X).ι (routeEntBlock X) (routeEntField X) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (routeInputs_spec X (routeTyping X)).2))

/-- **The entrance coupons of the seed are typed** (Lemma 14.20 and Theorem 14.1): the facts of the
typed entrance input. -/
theorem routeEnt_spec :
    (routeEnt X).N = period ∧
      (∀ s j, 1 ≤ j → j ≤ period → ((routeEnt X).str s j).length ≤ 2 * period + 1) ∧
      (∀ s n, ((routeEnt X).zword s n).length ≤ period + 1) ∧
      EntranceTyped (routeTable X (routeTyping X)) (routeEnt X) ∧
      (routeEnt X).VertexStates (framedFieldsOf D) (framedLegal D) ∧ (routeTableInputs X).FixedAtTypes (routeEnt X) ∧
      ∀ s n, n < (routeEnt X).fieldCount s →
        (([] : Word), (routeEnt X).zword s n ++ [((routeTable X (routeTyping X)).L.strand s, false)]) ∈
          (routeTableInputs X).decoderTypes ((routeEnt X).dec s n) :=
  have h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (routeInputs_spec X (routeTyping X)).2))
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **The strings of the entrance of the route are not empty**: the padded strings of the
grades `1, …, N`. -/
theorem routeEnt_str_ne {s : Bool} {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N) : (routeEnt X).str s j ≠ [] :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (routeInputs_spec X (routeTyping X)).2))).2.2.2.2.2.2.2.2 s j h₁
    (by rw [(routeEnt_spec X).1] at h₂; exact h₂)

/-- **The table side of the even record route at the route** (for Lemma 14.13):
`EvenTableSide.ofRoute` at the letters, the replay table, the key data, the datum and the coupons of the route, the
rails and the bank currents, no strip, no chart entry, the passages of the dual rails, the line letters off the rails,
the entrance coupons of the seed and the folded extraction of the table. -/
def routeTableSide : EvenTableSide D DL DR C :=
  EvenTableSide.ofRoute D DL DR C (routeLetters X).K (routeLetters X).ι.toRatAlgHom (routeLetters X).ι_emb
    (routeLetters X).star_emb ((routeLetters X).sqrtQ X.fixed) ((routeLetters X).sqrtQ_sq X.fixed)
    (routeTable X (routeTyping X)) (routeLetters X).keyOf (routeOldLetters_keys X (routeTyping X))
    (routeLetters X).fine (routeLetters X).embed (routeLetters X).current (routeKeyData X (routeTyping X))
    (routeLetters X).codeWord (routeLetters X).codeCurrent (routeLetters X).codeEmbed
    (routeActualFor X (routeTyping X)) (routeFine_key X (routeTyping X)) (routeCurrent_key X (routeTyping X))
    (routeNames_old X (routeTyping X)) (routeNames_phys X (routeTyping X)) (routeNames_nodup X (routeTyping X))
    (routeDatumAt X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeDatum_rangeSection X (routeTyping X)) (routeLetters X).conj_emb
    (routeRail X) (routeRailIn X (routeTyping X)) (routeRail_strand X (routeTyping X))
    (routeStrands_ne X (routeTyping X)) (fun M => M ∈ (routeLetters X).bankLetterList)
    (fun M hM x => routeCur_closed X (routeTyping X) M hM x) (routeRail_bankLetter X) (fun _ hM => decide_eq_true hM)
    (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    routeStripShape
    (route_strip_entries X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X))
    (routeRotTable X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
    (routeLine_old X (routeTyping X)) (routeClosureExtra X (routeTyping X)) (routeCoreNodup X (routeTyping X))
    (fun Y M hY hM => routeTransportEntries X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) Y M hY hM)
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (route_chart_entries X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeEntBlock X) (routeEntField X) (routeEnt X)
    ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)

/-- **The old and further labels of the key data are occurrences of the typing of the route.** -/
theorem routeTyping_listOne {l : ℕ}
    (h : l ∈ (routeTable X (routeTyping X)).oldLabels ∨ l ∈ (routeKeyData X (routeTyping X)).extraLabels) :
    (routeTyping X).listOne l = false :=
  h.elim (fun ho => EvenTableInputs.routeTypingAt_listOne_old ho)
    (fun hx => EvenTableInputs.routeTypingAt_listOne_decoder (route_fd X) hx)

/-- **The decoders are further labels of the key data of the route** (Lemma 14.37). -/
theorem routeKeyData_decoders : ∀ s, ∀ d ∈ (routeTable X (routeTyping X)).decoders s,
    d ∈ (routeKeyData X (routeTyping X)).extraLabels :=
  fun _ _ hd => List.mem_append_left _ (List.mem_append_right _ (mem_decoderLabels hd))

/-- **The island strips of the route** (Lemma 14.37): the labels of the enlarged strips of the
island cores, the strips of
list `1` of the recipe data at the route. -/
def routeStripL (l : ℕ) : Bool :=
  decide (∃ s, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl s))

/-- A strip label of the route is a strip core label of the table. -/
theorem routeStripL_sl : ∀ l, routeStripL X l = true →
    ∃ s, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl s) :=
  fun _ h => of_decide_eq_true h

/-- **The transports of a shaped state run through the letter transports of the route** (Section 14): over an old word
from a bank current the running current of the transport of the route is that of the letters (`routeTrW`). -/
theorem routeShaped_routeTr {coreShape : ℕ → Word × Word → Prop} {p : MacroState}
    (h : p.ListOneShaped (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
      (routeLetters X).letterTr (routeRail X) routeStripShape coreShape
      (fun M => M ∈ (routeLetters X).bankLetterList)) :
    p.ListOneShaped (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
      (routeTr (routeKeyData X (routeTyping X))) (routeRail X) routeStripShape coreShape
      (fun M => M ∈ (routeLetters X).bankLetterList) := by
  intro v hv r hr c hc
  obtain ⟨htr, hcp, hst, hisl, hlast⟩ := h v hv r hr c hc
  refine ⟨fun e => ?_, hcp, hst, hisl, hlast⟩
  obtain ⟨Y, M, hY, hM, hs, ht⟩ := htr e
  exact ⟨Y, M, hY, hM, hs, by rw [ht, (routeTrW X (routeTyping X) Y hY M hM).1]⟩

/-- **Every node of a terminal state typed at the typing of the route is represented by its expression** over the table
side of the route (Lemmas 14.34 and 14.37), with node scale `1`: `EvenTableSide.reps` at the route,
its hypotheses read off
the typing of the state. -/
theorem routeTableSide_reps {p : MacroState} (terminal : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ p.1.2.2,
      NodeRep (dim := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).letterDim)
        (mat := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signatureMat)
        (X := (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (ws := compressWords drawingProg drawingAddr p) (D := (routeTable X (routeTyping X)).alphabet.dim)
        (addr := drawingAddr p) v.2
        (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) p.1.1 (compressWords drawingProg drawingAddr p)
          (drawingAddr p) (drawingRa p) v)
        fun col => nodeScale (routeTable X (routeTyping X)) (fun _ _ => 1) p.1.1 v *
          vertexTensor (routeTable X (routeTyping X)).alphabet p.1.1 (macroWord p.1) col v := by
  obtain ⟨typedNT, labelsNT⟩ := (routeCouponsAt X (routeTyping X)).routeCoreTyped_of_routeTyped
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) terminal.oldNodes typed rfl rfl
    (fun _ h => routeTyping_listOne X h) (routeKeyData_decoders X)
  exact (routeTableSide X).reps p terminal typedNT (fun c hc hl => List.mem_append.mpr (labelsNT c hc hl))
    typed.2.2.1 (routeShaped_routeTr X typed.2.2.2) (chartTyped_of_shaped _ terminal.oldNodes typed.2.2.2 _)
    (FreshPiecesAt.freshPiecesOne_drawing
      ((routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) _ _)
      ((routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) _ _)
      (freshPiecesAt_of_shaped _ typed.2.2.2) (lastPieces_of_shaped typed.2.2.2))

/-- **Every node of the respelled state of a terminal state typed at the typing of the route is represented by its
expression** (Lemmas 14.34 and 14.37): the respelled state is terminal and route-typed. -/
theorem routeTableSide_reps_respell {p : MacroState} (terminal : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2,
      NodeRep (dim := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).letterDim)
        (mat := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signatureMat)
        (X := (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (ws := compressWords drawingProg drawingAddr (respellState p))
        (D := (routeTable X (routeTyping X)).alphabet.dim) (addr := drawingAddr (respellState p)) v.2
        (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState p).1.1
          (compressWords drawingProg drawingAddr (respellState p)) (drawingAddr (respellState p))
          (drawingRa (respellState p)) v)
        fun col => nodeScale (routeTable X (routeTyping X)) (fun _ _ => 1) (respellState p).1.1 v *
          vertexTensor (routeTable X (routeTyping X)).alphabet (respellState p).1.1 (macroWord (respellState p).1) col
            v :=
  routeTableSide_reps X (respellState_terminal _ p terminal hprobes)
    (MacroState.routeTyped_respell _ _ terminal.wellFormed typed)

/-- **The rails of the route are closed under the dual**: a rail is a letter name. -/
theorem routeRail_dual (a : Letter) : routeRail X (dualLetter a) = routeRail X a := rfl

/-- **The recipe datum of the route at a state** (Section 12): the terminal datum of the respelled state, over
the node tables of the table side of the route, its letter sources and its rails. -/
def routeRecipeDatum (p : MacroState) : RecipeDatum :=
  terminalDatum (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (routeRail X) (routeTableSide X).NT (respellState p)

/-- **The recipe datum of the route holds its laws at the respelled terminal state** (`DatumLaws`,
Lemma 14.37), over the
table side of the route and the carrying coupons of the route datum, from the typing of the state, its label and word
facts and the tables given: the coupons of the owners are those of the typing (the occurrences carry no position,
`RouteCoupons.routeCarries_occOf`), and the island strips and leaves are of list `1` with the island cores. -/
theorem routeTableSide_datumLaws (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
    (hsl : ∀ l, stripL l = true →
      ∃ s, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl s))
    {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hnodup : (nodeStartPlaces (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p).Nodup)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (htab : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j < ((respellState p).1.1.word c.2.2).length,
        tableSrc c.1 ((chainSkeleton (respellState p)).2 c.2.1) ((chainSkeleton (respellState p)).2 c.2.2) j =
          letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) c.1
            ((respellState p).1.1.word c.2.1).length ((respellState p).1.1.word c.2.2).length j) :
    DatumLaws ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      ((routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) tableSrc stripL (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (routeRecipeDatum X p) (respellState p) := by
  unfold routeRecipeDatum
  set Tb := routeTable X (routeTyping X)
  set H := routeCouponsAt X (routeTyping X)
  set f := rangeSection (routeLetters X).K
  set conj := starRingEnd (routeLetters X).K.K
  obtain ⟨typedNT, labelsNT⟩ := H.routeCoreTyped_of_routeTyped f conj hT.oldNodes typed rfl rfl
    (fun _ h => routeTyping_listOne X h) (routeKeyData_decoders X)
  have hC : CouponFacts (routeTableSide X).NT.listOne
      ((routeDatumAt X (routeTyping X)).routeExpansion f conj (routeRail X) (routeTableSide X).table)
      (routeTableSide X).NT (H.routeCarries f conj) Tb.transportLabel (routeCoreOf Tb Tb.islandLabel)
      (routeChartL Tb) p :=
    { listOneEq := rfl
      fresh := H.routeCoreNodeTables_freshFlags f conj _ _
      inFlagsEq := H.routeCoreNodeTables_inFlags f conj _ _
      occ := occ_of_typed _ _ _ _ (fun l => l ∈ Tb.oldLabels ∨ l ∈ (routeKeyData X (routeTyping X)).extraLabels)
        typedNT labelsNT (H.routeCarries_occOf f conj (routeDatum_rangeSection X (routeTyping X)) Tb.transportLabel
          (routeCoreOf Tb Tb.islandLabel) (routeRail X) (routeTableSide X).table)
      heads := FreshPiecesAt.heads (freshPiecesAt_of_shaped _ typed.2.2.2) _
      lasts := lastPieces_of_shaped typed.2.2.2 }
  have hcore : ∀ l k, routeCoreOf Tb Tb.islandLabel l = some k →
      (routeTableSide X).NT.listOne l = true ∧ l ≠ Tb.transportLabel := by
    intro l k hk
    obtain ⟨rfl, hk'⟩ := routeCoreOf_mem hk
    obtain ⟨s, hs⟩ := mem_islandLabels_of_routeCoreOf Tb hk
    exact ⟨H.routeCoreNodeTables_listOne_core f conj _ _ hk',
      fun e => Tb.transportLabel_not_mem_islandLabels s (e ▸ hs)⟩
  refine datumLaws_respell Tb (routeTypes Tb (routeKeyData X (routeTyping X)).couponType
    (routeKeyData X (routeTyping X)).extraTypes) _ _ _ tableSrc _ (routeRail X) hT hprobes hlabels typed.2.2.1
    typed.2.2.2 (routeCoreNodup X (routeTyping X)) hOnce hLC hnodup hports (kinds_of_recordNodes Tb hT.oldNodes) hC
    ?_ (fun l hl => ?_) (fun l b hb => hcore l _ hb) htab (routeRail_dual X)
  · exact decide_eq_true (by simp [routeCoreListOne, routeListOne] :
      Tb.transportLabel ∈ routeCoreListOne Tb Tb.transportLabel Tb.islandLabel)
  · obtain ⟨s, hs⟩ := hsl l hl
    exact ⟨(hcore l _ hs).1, (hcore l _ hs).2, s, hs⟩

end Route

end SymPlGH.Record.Direct
