module

public import SymPlGH.Even.Direct.Route.RouteTableDischarge
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions

/-!
# The tables of list `1` of the owners of the route

Section 14 (the transports through old words), Lemma 14.24
(Section 13: the two current arguments of a transport are bounded ends with their own positions), Theorem 14.1
(COPY of the rails), Lemma 14.37 (Section 14: the enlarged recipe of an island owner, its coupons on the
strand letter of their shore).

At a state whose list-`1` coupons are shaped (`MacroState.ListOneShaped`, the typing of the route), a coupon of list `1`
of an owner is a transport, COPY or a coupon of an island core of a kind the table reads (`listOne_owner_cases`): the
strips sit at no shape in an owner and no owner holds a chart. So its words are known: a transport goes from `X M` to
`N′ X`, COPY writes a word of one strand, and an island core coupon sits at the words of its island shape, on the
strand letter `A` of its shore. The targets of COPY, of the unit and the split of the enlarged COPY and of the closures
of the charts, and the source of an enlarged strip, are words of strand letters, rails of the route
(`target_rail_of_shaped`, `stripSource_of_shaped`). An output of a table of list `1` without a partner through the join
of its table is then the new current `N′` of a transport or lies on the rails (`joinPartner_none_of_shaped`): the
transport continues every output but its first, an enlarged strip and an enlarged leaf continue every output, and the
outputs of the other tables lie on the rails.

At the route the decorated replay of the respelled terminal state holds the shapes of the tables of its owners
(`routeOwnerTables_shape`, the hypothesis `hsh` of `routeTablesJoin`, `routeCouponsOut`, `route_out_length` and
`cutLinks_route`): every segment of the words of an owner is one compiled letter, the pieces of the transports and of
the fresh first outputs are letters, the transports, the enlarged strips and the enlarged leaves have the segments of
their shapes, and the other tables write on the rails; and its outputs without a partner through a join are the new
currents of the transports or rails (`routeOwnerTables_joinPartner_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The words of the coupons of list `1` of a shaped state -/

section Words

variable {L : ExactFieldPresentation} [StarRing L.K] (T : ReplayTable L.K) (types : ℕ → List (Word × Word))
  {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop} {cur : ℕ → Prop}
  {m : MacroState}

/-- **A coupon of list `1` of an owner of a shaped state** (Theorem 14.1 and Lemma 14.37) is a transport, COPY from
the empty word to a word of one strand, or a coupon of an island core of a kind the table reads, at the words of its
kind: the strips sit at no shape in an owner, and no owner holds a chart. -/
theorem listOne_owner_cases
    (hshaped : m.ListOneShaped T T.transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hstrip : ∀ s u v, ¬ stripShape s u v) (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    {v : MacroVertex} (hv : v ∈ m.1.2.2) {r : Expr} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hL : c.1 ∈ routeCoreListOne T T.transportLabel T.islandLabel) :
    c.1 = T.transportLabel ∨ (c.1 = T.L.copy ∧ m.1.1.word c.2.1 = [] ∧ OnOneStrand T rail (m.1.1.word c.2.2)) ∨
      ∃ k, routeCoreOf T T.islandLabel c.1 = some k ∧
        coreShapeAt T types T.islandLabel k (m.1.1.word c.2.1, m.1.1.word c.2.2) := by
  obtain ⟨-, hcp, hst, hisl, -, hch, -⟩ := hshaped v hv r hr c hc
  rw [routeCoreListOne, routeListOne] at hL
  rcases List.mem_append.mp hL with hL | hL
  · rcases List.mem_append.mp hL with hL | hL
    · rcases List.mem_append.mp hL with hL | hL
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with h | h | h | h
        · exact absurd (hst false h) (hstrip _ _ _)
        · exact absurd (hst true h) (hstrip _ _ _)
        · exact Or.inr (Or.inl ⟨h, hcp h⟩)
        · exact Or.inl h
      · exact absurd hL (hch false)
    · exact absurd hL (hch true)
  · obtain ⟨⟨l, k⟩, hk, hl⟩ := List.mem_map.mp hL
    simp only at hl
    subst hl
    have hrc : routeCoreOf T T.islandLabel c.1 = some k := coreKindAt_of_mem hnd hk
    obtain ⟨s, hs⟩ := mem_islandLabels_of_routeCoreOf T hrc
    exact Or.inr (Or.inr ⟨k, hrc, coreShapeAt_of_coreShapeOf hnd hrc (hisl s hs)⟩)

/-- The letter of a recipe at a place of a word is a letter of the word. -/
theorem letterOf_mem {ws : WordProgram} {a j : ℕ} (hj : j < (ws.word a).length) :
    Expr.letterOf ws (a, j) ∈ ws.word a := by
  unfold Expr.letterOf
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-- **The coupons of the island cores but the enlarged strips and leaves write strand letters** (Lemma 14.37): the
unit and the split of the enlarged COPY and the closure of a chart write strand letters of their shore. -/
theorem coreTarget_rail (hrailS : ∀ s b, rail (T.L.strand s, b) = true) {k : CoreKind} {u w : Word}
    (hk : coreShapeAt T types T.islandLabel k (u, w)) (hsl : ∀ b, k ≠ .sl b) (hdl : ∀ b, k ≠ .dl b) :
    ∀ a ∈ w, rail a = true := by
  have hon : ∀ a ∈ w, ∃ s b, a = (T.L.strand s, b) := by
    cases k with
    | cu s =>
        simp only [coreShapeAt, Prod.mk.injEq] at hk
        rw [hk.2]
        intro a ha
        simp only [IslandShape.target, enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact ⟨s, _, rfl⟩
    | dp s =>
        simp only [coreShapeAt, Prod.mk.injEq] at hk
        rw [hk.2]
        intro a ha
        simp only [IslandShape.target, enlargedLegWord, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact ⟨s, _, rfl⟩
    | sl b => exact absurd rfl (hsl b)
    | dl b => exact absurd rfl (hdl b)
    | cl s ch =>
        obtain ⟨⟨N, hN⟩, -⟩ := hk
        simp only [Prod.mk.injEq] at hN
        rw [hN.2]
        intro a ha
        simp only [IslandShape.target, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact ⟨s, _, rfl⟩
  intro a ha
  obtain ⟨s, b, rfl⟩ := hon a ha
  exact hrailS s b

/-- **The targets of the tables of list `1` of an owner of a shaped state off the transports, the enlarged strips and
the enlarged leaves lie on the rails** (Theorem 14.1 and Lemma 14.37): COPY writes a word of one
strand, the unit and the split
of the enlarged COPY and the closure of a chart write strand letters of their shore. -/
theorem target_rail_of_shaped
    (hshaped : m.ListOneShaped T T.transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hstrip : ∀ s u v, ¬ stripShape s u v) (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (hrailS : ∀ s b, rail (T.L.strand s, b) = true)
    {v : MacroVertex} (hv : v ∈ m.1.2.2) {r : Expr} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hL : c.1 ∈ routeCoreListOne T T.transportLabel T.islandLabel)
    (htl : c.1 ≠ T.transportLabel) (hsl : ∀ b, routeCoreOf T T.islandLabel c.1 ≠ some (.sl b))
    (hdl : ∀ b, routeCoreOf T T.islandLabel c.1 ≠ some (.dl b)) :
    ∀ j < (m.1.1.word c.2.2).length, rail (Expr.letterOf m.1.1 (c.2.2, j)) = true := by
  intro j hj
  have hmem := letterOf_mem hj
  rcases listOne_owner_cases T types hshaped hstrip hnd hv hr hc hL with h | ⟨-, -, s, hs⟩ | ⟨k, hrc, hk⟩
  · exact absurd h htl
  · exact (hs _ hmem).1
  · exact coreTarget_rail T types hrailS hk (fun b e => hsl b (e ▸ hrc)) (fun b e => hdl b (e ▸ hrc)) _ hmem

/-- **The source of an enlarged strip of an owner of a shaped state is the leg between the two rails** (Lemma 14.37):
three strand letters of its shore. -/
theorem stripSource_of_shaped
    (hshaped : m.ListOneShaped T T.transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup) (hrailS : ∀ s b, rail (T.L.strand s, b) = true)
    {v : MacroVertex} (hv : v ∈ m.1.2.2) {r : Expr} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) {b : Bool} (hk : routeCoreOf T T.islandLabel c.1 = some (.sl b)) :
    (m.1.1.word c.2.1).length = 3 ∧
      ∀ i < (m.1.1.word c.2.1).length, rail (Expr.letterOf m.1.1 (c.2.1, i)) = true := by
  obtain ⟨-, -, -, hisl, -⟩ := hshaped v hv r hr c hc
  obtain ⟨s, hs⟩ := mem_islandLabels_of_routeCoreOf T hk
  obtain ⟨Y, -, hY⟩ := coreShapeAt_of_coreShapeOf hnd hk (hisl s hs)
  simp only [Prod.mk.injEq] at hY
  rw [hY.1]
  refine ⟨rfl, fun i hi => ?_⟩
  have hmem : Expr.letterOf m.1.1 (c.2.1, i) ∈ (IslandShape.sl (T.L.strand b) Y).source := by
    rw [← hY.1]
    exact letterOf_mem (by rw [hY.1]; exact hi)
  simp only [IslandShape.source, enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h <;> rw [h] <;> exact hrailS b _

/-- The output `j` of an enlarged strip has a source in the words of the strip. -/
theorem slLetterSrc_some_lt {n m j : ℕ} (hj : j < m) : ∃ i, slLetterSrc n m j = some i ∧ i < n + m := by
  unfold slLetterSrc
  split_ifs with h1 h2
  · exact ⟨_, rfl, by omega⟩
  · exact ⟨_, rfl, by omega⟩
  · exact ⟨_, rfl, by omega⟩

/-- **An output of a table of list `1` with a source in the words of the table has a partner through its join.** -/
theorem joinPartner_coupon_of_src {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {l s t j i : ℕ} (hl : listOne l = true) (hj : j < (ws.word t).length)
    (hi : tsrc l (ws.word s).length (ws.word t).length j = some i)
    (hlt : i < (ws.word s).length + (ws.word t).length) :
    Expr.joinPartner ws listOne tsrc (.coupon l s t) ((t, j), false) ≠ none := by
  simp only [Expr.joinPartner, hl, ↓reduceIte, true_and, hj, hi]
  split_ifs with h1 h2
  · simp
  · simp
  · omega

/-- **An output of a table of list `1` of an owner of a shaped state without a partner through the join of its table
is the new current of a transport or a rail** (Theorem 14.1 and Lemmas 14.24 and 14.37): a transport continues
every output but its first, the new current `N′`; an enlarged strip and an enlarged leaf continue every output; COPY,
the unit and the split of the enlarged COPY and the closures of the charts write on the rails. -/
theorem joinPartner_none_of_shaped
    (hshaped : m.ListOneShaped T T.transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hstrip : ∀ s u v, ¬ stripShape s u v) (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (hrailS : ∀ s b, rail (T.L.strand s, b) = true) {listOne : ℕ → Bool}
    {v : MacroVertex} (hv : v ∈ m.1.2.2) {r : Expr} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hL : c.1 ∈ routeCoreListOne T T.transportLabel T.islandLabel)
    (hl : listOne c.1 = true) {j : ℕ} (hj : j < (m.1.1.word c.2.2).length)
    (hnone : Expr.joinPartner m.1.1 listOne (letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel))
      (.coupon c.1 c.2.1 c.2.2) ((c.2.2, j), false) = none) :
    (c.1 = T.transportLabel ∧ j = 0) ∨ rail (Expr.letterOf m.1.1 (c.2.2, j)) = true := by
  have some_ne : ∀ i, letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel) c.1 (m.1.1.word c.2.1).length
      (m.1.1.word c.2.2).length j = some i → i < (m.1.1.word c.2.1).length + (m.1.1.word c.2.2).length → False :=
    fun i hi hlt => joinPartner_coupon_of_src hl hj hi hlt hnone
  by_cases htl : c.1 = T.transportLabel
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inl ⟨htl, h0⟩
    · exfalso
      obtain ⟨X, M, -, -, hs, ht⟩ := (hshaped v hv r hr c hc).1 htl
      have hj' := hj
      rw [ht] at hj'
      simp only [List.length_cons] at hj'
      refine some_ne (j - 1) ?_ ?_
      · simp only [letterSrcAt, htl, ↓reduceIte, tableSrcAt, Nat.pos_iff_ne_zero.mp h0]
      · rw [hs, ht]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  · rcases listOne_owner_cases T types hshaped hstrip hnd hv hr hc hL with h | ⟨-, -, s, hs⟩ | ⟨k, hrc, hk⟩
    · exact absurd h htl
    · exact Or.inr (hs _ (letterOf_mem hj)).1
    · cases k with
      | sl b =>
          exfalso
          obtain ⟨i, hi, hlt⟩ := slLetterSrc_some_lt (n := (m.1.1.word c.2.1).length) hj
          exact some_ne i (by rw [letterSrcAt_sl htl hrc]; exact hi) hlt
      | dl b =>
          exfalso
          obtain ⟨Z, -, hZ⟩ := hk
          simp only [Prod.mk.injEq] at hZ
          have hj' := hj
          rw [hZ.2] at hj'
          simp only [IslandShape.target] at hj'
          refine some_ne (j + 1) ?_ ?_
          · rw [letterSrcAt_of_ne_sl (fun s' h => by rw [hrc] at h; cases h)]
            simp only [tableSrcAt, htl, ↓reduceIte, hrc]
          · rw [hZ.1, hZ.2]
            simp only [IslandShape.source, IslandShape.target, List.length_append, List.length_cons,
              List.length_nil]
            omega
      | cu b => exact Or.inr (coreTarget_rail T types hrailS hk (fun _ h => by cases h) (fun _ h => by cases h) _
          (letterOf_mem hj))
      | dp b => exact Or.inr (coreTarget_rail T types hrailS hk (fun _ h => by cases h) (fun _ h => by cases h) _
          (letterOf_mem hj))
      | cl b ch => exact Or.inr (coreTarget_rail T types hrailS hk (fun _ h => by cases h) (fun _ h => by cases h) _
          (letterOf_mem hj))

end Words

/-! ## The segments of the decorated replay -/

/-- **A segment on a letter node is one compiled letter.** -/
theorem segWidth_of_letter (Dd : ReplayDeco) (p : MacroState) {σ : ℕ × Bool × Bool × ℕ} {t : Letter × (ℕ × ℕ)}
    (h : (Dd.prog p).node σ.1 = .letter t) : segWidth (Dd.words p) σ = 1 := by
  unfold segWidth
  rw [show Dd.words p = eraseDecorated (Dd.prog p) from rfl, ← word_eraseDecorated, word_of_node_letter h]
  rfl

/-! ## The owners of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The strand letters are rails of the route**, in both orientations. -/
theorem routeRail_strandLetter (s b : Bool) : routeRail X ((routeTable X (routeTyping X)).L.strand s, b) = true :=
  routeRail_strand X (routeTyping X) s

/-- **The tables of list `1` of the owners of the respelled terminal state have the shapes of the route** (Theorem
14.1 and Lemmas 14.24 and 14.37): every segment of their words is one compiled letter (the segments of the recipe
words are letter nodes); the first piece of the target of a table whose first output starts a strand and the last
piece of the source of a transport are letters, in the compiled program as in the drawing (the compiled recipe words
are copies of the words of the drawing); the transports, the enlarged strips and the enlarged leaves have the segments
of their shapes, the source of an enlarged strip is the leg between the two rails; and every other table writes on the
rails. This is the hypothesis `hsh` of `routeTablesJoin`, `routeCouponsOut`, `route_out_length` and `cutLinks_route`. -/
theorem routeOwnerTables_shape {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true →
      RouteTableShape ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
        ((routeDeco X p).segsAt (respellState p)) (respellState p).1.1 (routeRail X)
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeChartL (routeTable X (routeTyping X))) c := by
  intro v hv r hr c hc hl
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hlaws := routeDeco_laws X hT hprobes typed hlabels hLC
  have hD := routeRecipeDatum_laws X hT hprobes typed hlabels hLC
  have hL : c.1 ∈ routeCoreListOne (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
      (routeTable X (routeTyping X)).islandLabel := of_decide_eq_true hl
  have hnd := routeCoreNodup X (routeTyping X)
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  have hwithin : ∀ a ∈ r.addresses, a < (respellState p).1.1.length :=
    addresses_lt _ r (hT'.wellFormed.recipes v hv r hr)
  have hraLt : ∀ a, derivedRa (fun _ => routeRecipeDatum X p) (respellState p) a <
      (compressWords (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).length := by
    intro a
    have h1 := derivedRa_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) a
    obtain ⟨extra, he⟩ := compressDeco_derived_ext (fun _ => routeRecipeDatum X p) (respellState p)
    simp only [compressWords, eraseDecorated, List.length_mapIdx, he, List.length_append]
    omega
  refine ⟨fun σ hσ => ?_, fun hh => ?_, fun e => ?_, hlaws.transports v hv r hr c hc, fun _ b hk => ?_,
    fun _ b hk => (hlaws.coreLetters v hv r hr c hc).2 b hk, fun htl hsl hdl => ?_⟩
  · rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨t', ht'⟩ := hD.recipes.oneLetter v hv r hr c.2.1 hs σ hσ
      exact segWidth_of_letter (routeDeco X p) (respellState p) ht'
    · obtain ⟨t', ht'⟩ := hD.recipes.oneLetter v hv r hr c.2.2 ht σ hσ
      exact segWidth_of_letter (routeDeco X p) (respellState p) ht'
  · obtain ⟨-, c', rest, hsp, hc'⟩ := FreshPiecesAt.heads
      (freshPiecesAt_of_shaped (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        typed'.2.2.2) (routeTableSide X).NT.listOne v hv r hr c hc hl hh
    have hcopy := spinePieces_copyRel (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p)
      (recipeAddrs_of_owner hv hr ht)) (hwithin _ ht) (hraLt _)
    rw [hsp] at hcopy
    obtain ⟨c'', rest'', hrel, -, hsp'⟩ := List.forall₂_cons_left_iff.mp hcopy
    exact ⟨c'', rest'', hsp', (congrArg List.length hrel.word).trans hc'⟩
  · obtain ⟨init, c', hsp, hc'⟩ := lastPieces_of_shaped typed'.2.2.2 v hv r hr c hc e
    exact lastPiece_copyRel (copyRel_derivedRa (fun _ => routeRecipeDatum X p) (respellState p)
      (recipeAddrs_of_owner hv hr hs)) (hwithin _ hs) hsp hc'
  · exact ⟨hlaws.strips v hv r hr c hc (decide_eq_true ⟨b, hk⟩),
      stripSource_of_shaped (routeTable X (routeTyping X))
        (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
          (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 hnd (routeRail_strandLetter X) hv hr hc hk⟩
  · exact target_rail_of_shaped (routeTable X (routeTyping X))
      (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h) hnd (routeRail_strandLetter X)
      hv hr hc hL htl hsl hdl

/-- **An output of a table of list `1` of an owner of the respelled terminal state without a partner through the join
of its table is the new current of a transport or a rail** (Theorem 14.1 and Lemmas 14.24 and 14.37): the output
ends without a partner that `Expr.outEnd_reader` reads. -/
theorem routeOwnerTables_joinPartner_none {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j < ((respellState p).1.1.word c.2.2).length,
      Expr.joinPartner (respellState p).1.1 (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (.coupon c.1 c.2.1 c.2.2) ((c.2.2, j), false) = none →
        (c.1 = (routeTable X (routeTyping X)).transportLabel ∧ j = 0) ∨
          routeRail X (Expr.letterOf (respellState p).1.1 (c.2.2, j)) = true := by
  intro v hv r hr c hc hl j hj hnone
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  exact joinPartner_none_of_shaped (routeTable X (routeTyping X))
    (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h)
    (routeCoreNodup X (routeTyping X)) (routeRail_strandLetter X) hv hr hc (of_decide_eq_true hl) hl hj hnone

end Route

end SymPlGH.Record.Direct
