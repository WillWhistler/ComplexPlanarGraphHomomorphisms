module

public import SymPlGH.Even.Direct.Route.RouteEnvTables
public import SymPlGH.Even.Direct.Cut.CutRunEnds
public import SymPlGH.Even.Direct.CompactProgLetters
public import SymPlGH.Even.Direct.Route.RouteLabelLetters
public import SymPlGH.Even.Direct.Route.RouteStartCover
public import SymPlGH.Even.Direct.Route.RouteMergedReads
public import SymPlGH.Even.Direct.Route.RouteLiveData

/-!
# The letters read by the merged table of the route carry the names of their labels

Lemma 14.34 (every letter carries the start of its strand; the letters of one strand are one letter up
to the dual), Lemma 14.37 (every segment references a ribbon
interval or starts a fresh letter; the compressed program writes the recipe words of the decorated replay) and
Lemma 14.36 (the rails are put back into the keys).

The decorated letters read by the value of a key of the merged table of the route (`expandM`) are, at a key with a rail,
the letters of the nodes of its moved pieces or, at its blocks off the rails, letters read by the compact value of the
positions with sharing (`mem_pieceReads`), and at a key without a rail the letters read by that compact value in its
standalone nodes (`mem_expandM_routeMerged_letters`). When every such letter is the
letter of a letter node of the decorated replay up to the dual, with its label, and the first letter node of every label
of the decorated replay has, in the decorated program of the entry, the name of that letter, every letter read carries
the name of the first letter node of its label in the program of the entry, and the decorated replay has a letter node
of that name with that label (`TurnLettersNamed`, `turnLettersNamed_of_letterNodes`).

At the route:
* a stretch of a moved piece reads a word of the decorated replay at an address of a port or of a recipe word, moved
  with its word into the compressed program (`routePiece_letterNodes`, from `routePhiOfW_origins`);
* the compact values read the letters of the run nodes of the positions with sharing, letters of the decorated replay
  with their labels (`CutGraph.buildTurns_letterNodes`, from `runNode_letterNodes`);
* the letter nodes of one label of the decorated replay carry one name (`derivedDeco_labelLetters`), and the compressed
  program and the decorated replay find the same first letter at every label (`routeCompact_findSome_label`), so the
  program of the entry finds it too (`routeFindSome_compactProg`);
* hence every letter read by the merged table of the route carries the name of its label (`routeTurnLettersNamed`).

With the names of the letters read, the start facts of the route pass to the program of the entry and its expression
with the ports moved: a reference datum rejected by `routeRefOff` has a label without a typing start
(`routeRefOff_unmarked`, the hypothesis `hunm` of `rwRailSlots`), and the start of every reference slot accepted by
`routeRefOff` is read at its start variable by the reading of the start marks (`routeStarts_compact`, the hypothesis
`hstart` of `rwTurnValues`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The decorated letters read by a value -/

section Expand

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The decorated letters read by a value do not depend on its members.** -/
alias expandM_map_members := SymPlGH.Record.Direct.expandM_map

/-- **A value placed after a program reads the decorated letters it reads in its own program.** -/
alias expandM_shiftRefs_append := SymPlGH.Record.Direct.expandM_append_shiftRefs

/-- **The decorated letters read by the merged table of the route at a key** (Lemmas 14.36 and 14.37), with their
letters: at a key with a rail, letters of the nodes of its moved pieces, or, at its blocks off the rails, letters read
by the compact value of the positions with sharing; at a key without a rail, letters read by that compact value in the
standalone nodes. -/
theorem mem_expandM_routeMerged_letters (S : SharedPositions R) (Pc : DecoProgram) (tab : List (ℕ × ℕ))
    (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R))) (hbase : S.words[0]? = some .one) (off : ℕ)
    {x : DecoLetter × ℕ}
    (hx : x ∈ expandM (compactProg S Pc) ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit []))) :
    (∃ w b s e y, (.inr (w, b, s, e, y) : KeyPiece R) ∈ ((moveOrigins tab origs).lookup off).getD [] ∧
      ∃ u ∈ decoWordAt (compactProg S Pc) w b, u.erase = x.1.erase) ∨
    ∃ τ, S.turns.lookup off = some τ ∧ ∃ z ∈ expandM S.extra τ, z.1.erase = x.1.erase := by
  rw [routeMerged_turns] at hx
  have hm := lookup_mergeTurnsW (compactProg S Pc) S.words (fun _ => (1 : Unit)) hbase rail
    (compactTurns S Pc.length) (moveOrigins tab origs) (extendsW_refl _) (extendsW_refl _) off
  rw [lookup_map_sel] at hm
  have hx' : (x.1, (1 : Unit)) ∈ expandM (compactProg S Pc) (mergedOracle (compactProg S Pc)
      (groupWordValue S.words fun _ => (1 : Unit)) rail (compactTurns S Pc.length)
      (fun o => ((moveOrigins tab origs).lookup o).getD []) off) := by
    rw [← hm]
    revert hx
    cases (mergeTurnsW (compactProg S Pc) S.words rail (compactTurns S Pc.length) (moveOrigins tab origs)
        (mergeKeys (compactTurns S Pc.length) (moveOrigins tab origs)) S.words).1.lookup off with
    | none =>
        intro hx
        simp [expandM] at hx
    | some σ =>
        intro hx
        simp only [Option.map_some, Option.getD_some, expandM_map_members]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hright : ∀ z ∈ expandM (compactProg S Pc) (((compactTurns S Pc.length).lookup off).getD (.lit [])),
      ∃ τ, S.turns.lookup off = some τ ∧ ∃ z' ∈ expandM S.extra τ, z'.1 = z.1 := by
    intro z hz
    rw [lookup_compactTurns] at hz
    cases hτ : S.turns.lookup off with
    | none =>
        rw [hτ] at hz
        exact absurd hz List.not_mem_nil
    | some τ =>
        rw [hτ, Option.map_some, Option.getD_some, compactProg, expandM_shiftRefs_append] at hz
        exact ⟨τ, rfl, z, hz, rfl⟩
  simp only [mergedOracle, mergeKey] at hx'
  split_ifs at hx' with hr
  · have hv := expandM_mergeKey_rail (compactProg S Pc) (groupWordValue S.words fun _ => (1 : Unit)) rail
      (((compactTurns S Pc.length).lookup off).getD (.lit [])) (((moveOrigins tab origs).lookup off).getD []) hr
    have hmem : letterValue (groupWordValue S.words fun _ => (1 : Unit)) (x.1, (1 : Unit)) ∈
        (((moveOrigins tab origs).lookup off).getD []).flatMap
          (pieceReads (compactProg S Pc) (groupWordValue S.words fun _ => (1 : Unit)) rail
            (((compactTurns S Pc.length).lookup off).getD (.lit []))) := by
      rw [← hv]
      unfold mergeKey
      simp only [hr, ↓reduceIte]
      exact List.mem_map.mpr ⟨_, hx', rfl⟩
    obtain ⟨q, hq, hqr⟩ := List.mem_flatMap.mp hmem
    rcases q with s' | ⟨w, b, s, e, y⟩
    · exact absurd hqr List.not_mem_nil
    · rcases mem_pieceReads (compactProg S Pc) (groupWordValue S.words fun _ => (1 : Unit)) rail _ hqr with
        ⟨u, hu, huv⟩ | ⟨j, m, b', hj, u, hu, huv⟩
      · refine Or.inl ⟨w, b, s, e, y, hq, u, hu, ?_⟩
        have h1 := congrArg (fun v => v.1) huv
        simpa [letterValue] using h1
      · obtain ⟨τ, hτ, z', hz', hzl⟩ := hright (u, m) (mem_expandM_of_ref_mem_partsOf (compactProg S Pc) _ hj hu)
        refine Or.inr ⟨τ, hτ, z', hz', ?_⟩
        have h1 := congrArg (fun v => v.1) huv
        rw [hzl]
        simpa [letterValue] using h1
  · right
    rw [expandM_map_members] at hx'
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx'
    obtain ⟨τ, hτ, z', hz', hzl⟩ := hright z hz
    refine ⟨τ, hτ, z', hz', ?_⟩
    have h1 : z.1 = x.1 := by simpa using congrArg (fun v => v.1) hzx
    rw [hzl, h1]

end Expand

/-! ## The names of the letters read -/

section Names

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Every letter read carries the name of its label** (Lemma 14.34): when every decorated letter read by the values of
a table is the letter of a letter node of a program `Q` up to the dual, with its label, and the program `P` finds as the
letter of every label of a letter node of `Q` the name of that letter node, every letter read has the name of the first
letter node of its label in `P`, and `Q` has a letter node of that name with that label (`TurnLettersNamed`). -/
theorem turnLettersNamed_of_letterNodes (P Q : DecoProgram) (turns : List (ℕ × DecoSel R ℕ))
    (hread : ∀ off, ∀ x ∈ expandM P ((turns.lookup off).getD (.lit [])),
      ∃ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ Q ∧ x.1.1.1 = q.1.1 ∧ x.1.2.1 = q.2)
    (hfirst : ∀ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ Q → P.findSome? (nodeLetterAt q.2) = some q.1.1) :
    TurnLettersNamed P Q turns := by
  intro off x hx
  obtain ⟨q, hq, hn, hl⟩ := hread off x hx
  refine ⟨?_, q.1.2, ?_⟩
  · have hf := hfirst q hq
    rw [← hl] at hf
    simp only [labelNodeLetter, hf, Option.getD_some, hn]
  · rw [hn, hl]
    exact hq

/-- **The names of the letters read pass to a table reading no other letters** (Lemma 14.34): when every letter read by
the values of a table `turns'` has the name and the label of a letter read by the values of `turns`, the letters read
by `turns'` carry the names of their labels when those of `turns` do. -/
theorem turnLettersNamed_of_names {P Q : DecoProgram} {turns turns' : List (ℕ × DecoSel R ℕ)}
    (h : TurnLettersNamed P Q turns)
    (h' : ∀ off, ∀ x ∈ expandM P ((turns'.lookup off).getD (.lit [])), ∃ off',
      ∃ z ∈ expandM P ((turns.lookup off').getD (.lit [])), z.1.1.1 = x.1.1.1 ∧ z.1.2.1 = x.1.2.1) :
    TurnLettersNamed P Q turns' := by
  intro off x hx
  obtain ⟨off', z, hz, hn, hl⟩ := h' off x hx
  obtain ⟨h1, o, h2⟩ := h off' z hz
  rw [hn, hl] at h1
  rw [hn, hl] at h2
  exact ⟨h1, o, h2⟩

/-- The letter of a letter of a word of a program up to the dual, with its name and label. -/
theorem letterNode_name_of_mem_decoWordAt {P : DecoProgram} {j : ℕ} {b : Bool} {u : DecoLetter}
    (hu : u ∈ decoWordAt P j b) : ∃ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ P ∧ u.1.1 = q.1.1 ∧ u.2.1 = q.2 := by
  obtain ⟨q, hq, hqu, hql⟩ := exists_letterNode_of_mem_decoWordAt hu
  refine ⟨q, hq, ?_, hql⟩
  rcases hqu with h | h <;> simp [h, dualLetter]

end Names


/-! ## The letters of the compact values -/

namespace CutGraph

open SymPlGH.Algorithm.Bands

section Runs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **The compact values of the positions with sharing read letters of the decorated replay with their labels**
(Section 12): the value of a key is the join of the terms of its segments, a reference to the run node of every run
(`lookup_build_turns`, `mem_expandM_joinSels`), whose letters are letters of the decorated replay up to the dual, with
their labels (`runNode_letterNodes`). -/
theorem buildTurns_letterNodes
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) :
    ∀ off τ, (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.turns.lookup off = some τ →
      ∀ z ∈ expandM (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
          p TP ss rd).build.extra τ,
        ∃ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ (termDeco NT listOne tsrc rail p).prog p ∧ z.1.1.1 = q.1.1 ∧
          z.1.2.1 = q.2 := by
  intro off τ hτ z hz
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  rw [lookup_build_turns] at hτ
  cases hk : c.keys.lookup off with
  | none =>
      rw [hk] at hτ
      simp at hτ
  | some segs =>
      rw [hk, Option.map_some, Option.some.injEq] at hτ
      subst hτ
      obtain ⟨σ', hσ', hzσ⟩ := mem_expandM_joinSels c.build.extra _ hz
      obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp hσ'
      have hsegs : sg ∈ c.segs :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup _ off _ hk, hsg⟩)
      rcases sg with s | ⟨st, len, rev, dual, g⟩
      · simp [CutReads.segSel, expandM] at hzσ
      · simp only [CutReads.segSel, expandM, List.mem_map] at hzσ
        obtain ⟨u, hu, rfl⟩ := hzσ
        obtain ⟨q, hq, hqu, hql⟩ := runNode_letterNodes X NT T carries tableSrc stripL hpos transportLabel coreOf
          chartL listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd _ _ ⟨st, len, rev, dual, g, hsegs, rfl⟩ u hu
        refine ⟨q, hq, ?_, hql⟩
        show u.1.1 = q.1.1
        rcases hqu with h | h <;> simp [h, dualLetter]

end Runs

end CutGraph

/-! ## At the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open SymPlGH.Record.Direct.KeyRuns

/-- **The letter nodes of one label of the decorated replay of the route carry one name** (Lemma 14.34): one letter up
to the dual (`derivedDeco_labelLetters`). -/
theorem routeReplay_name_eq {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {t t' : Letter × (ℕ × ℕ)} (ht : DecoNode.letter t ∈ (routeDeco X p).prog (respellState p))
    (ht' : DecoNode.letter t' ∈ (routeDeco X p).prog (respellState p)) (hl : t.2 = t'.2) : t'.1.1 = t.1.1 := by
  rcases derivedDeco_labelLetters _ _ _ _ _ _ _ _ _ _ (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes _ _
    ht ht' hl with h | h <;> simp [h, dualLetter]

/-- **The program of an entry of the route finds, at the label of every letter node of the decorated replay, the name
of that letter node** (Lemma 14.34): the compressed program finds the first letter node of the label of the
decorated replay (`routeCompact_findSome_label`), whose name is the name of every letter node of the label
(`routeReplay_name_eq`); its slice nodes and the standalone nodes after it do not change what it finds. -/
theorem routeFindSome_compactProg {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (KeyRuns.termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X p).prog (respellState p) →
      (compactProg Sh (KeyRuns.compactDecoW (respellState p) (slpChains (respellState p) S)
        (routeRecipeDatum X p).cuts)).findSome? (nodeLetterAt t.2) = some t.1.1 := by
  intro t ht
  have hC : ∀ e ∈ (slpChains (respellState p) S).2, e.2 < (slpChains (respellState p) S).1.length := fun e he =>
    ((KeyRuns.routeChainsOK X hT hprobes typed hlabels hLC hS).2.2 e he).1
  have hR : ((routeDeco X p).prog (respellState p)).findSome? (nodeLetterAt t.2) = some t.1.1 :=
    KeyRuns.findSome_nodeLetterAt_of_carry
      (fun t' ht' htl => routeReplay_name_eq X hT hprobes typed hlabels hLC ht ht' htl.symm) ⟨t, ht, rfl⟩
  have hD := (KeyRuns.routeCompact_findSome_label X hT hprobes typed hlabels hLC hS t.2).symm.trans hR
  obtain ⟨more, hmore⟩ := (KeyRuns.compactDecoW_prefix (respellState p) (slpChains (respellState p) S)
    (routeRecipeDatum X p).cuts hC).1
  have hW : (KeyRuns.compactDecoW (respellState p) (slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts).findSome? (nodeLetterAt t.2) = some t.1.1 := by
    rw [hmore, List.findSome?_append, hD, Option.some_or]
  unfold compactProg
  rw [List.findSome?_append, hW, Option.some_or]

/-- **A stretch of a moved piece of the route reads letters of the decorated replay with their labels** (Lemma 14.34):
the pieces sit at the addresses of ports and of recipe words, which the address map moves with their words into the
compressed program (`routePhiOfW_origins`). -/
theorem routePiece_letterNodes {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (KeyRuns.termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) (origs : List (ℕ × List (KeyPiece (routeRd X))))
    (horig : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ (origs.lookup off).getD [] →
      (∃ e', w = (routeDeco X p).addrOf (respellState p) e') ∨ ∃ t, w = (routeDeco X p).raOf (respellState p) t) :
    ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈
        ((moveOrigins (KeyRuns.phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) origs).lookup off).getD [] →
      ∀ u ∈ decoWordAt (compactProg Sh (KeyRuns.compactDecoW (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) w b,
        ∃ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ (routeDeco X p).prog (respellState p) ∧ u.1.1 = q.1.1 ∧
          u.2.1 = q.2 := by
  intro off w b s e y hmem u hu
  -- the piece before the move
  have hmove : ∃ w₀, (.inr (w₀, b, s, e, y) : KeyPiece (routeRd X)) ∈ (origs.lookup off).getD [] ∧
      w = KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
        (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) w₀ := by
    unfold moveOrigins at hmem
    rw [lookup_map_snd] at hmem
    cases hl : origs.lookup off with
    | none => simp [hl] at hmem
    | some ps =>
        rw [hl, Option.map_some, Option.getD_some] at hmem
        obtain ⟨q₀, hq₀, hq⟩ := List.mem_map.mp hmem
        rcases q₀ with s₀ | ⟨w₀, b₀, s₁, e₀, y₀⟩
        · simp [movePiece] at hq
        · simp only [movePiece, Sum.inr.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hq
          exact ⟨w₀, hq₀, rfl⟩
  obtain ⟨w₀, hw₀, rfl⟩ := hmove
  obtain ⟨hlt, hword⟩ := KeyRuns.routePhiOfW_origins X hT hprobes typed hlabels hLC hS origs horig off w₀ b s e y hw₀
  have hu' : u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) w₀ b := by
    have e1 : decoWordAt (compactProg Sh (KeyRuns.compactDecoW (respellState p) (slpChains (respellState p) S)
        (routeRecipeDatum X p).cuts)) (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X p)
          (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) w₀) b =
        decoWordAt ((routeDeco X p).prog (respellState p)) w₀ b := by
      unfold decoWordAt compactProg
      rw [DecoProgram.word_append _ _ hlt, hword]
    rwa [e1] at hu
  exact letterNode_name_of_mem_decoWordAt hu'

/-- **Every letter read by the merged table of the route carries the name of its label** (Lemmas 14.34, 14.36 and 14.37;
the hypothesis `hPcT` of the start facts of the route): over the program of the entry, the compressed
program of a straight-line program of the keys followed by the standalone nodes of positions with sharing `c.build`, at
a key with a rail a stretch of a moved piece reads letters of the decorated replay (`routePiece_letterNodes`), at a key
without a rail the compact value reads them (`hrun`, at the route `CutGraph.buildTurns_letterNodes`), and the program of
the entry finds the name of every label of the decorated replay (`routeFindSome_compactProg`). -/
theorem routeTurnLettersNamed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (KeyRuns.termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    (c : CutGraph.CutReads (routeRd X))
    (hrun : ∀ off τ, c.build.turns.lookup off = some τ → ∀ z ∈ expandM c.build.extra τ,
      ∃ q : Letter × (ℕ × ℕ), DecoNode.letter q ∈ (routeDeco X p).prog (respellState p) ∧ z.1.1.1 = q.1.1 ∧
        z.1.2.1 = q.2)
    (origs : List (ℕ × List (KeyPiece (routeRd X))))
    (horig : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ (origs.lookup off).getD [] →
      (∃ e', w = (routeDeco X p).addrOf (respellState p) e') ∨ ∃ t, w = (routeDeco X p).raOf (respellState p) t) :
    TurnLettersNamed (compactProg c.build (KeyRuns.compactDecoW (respellState p) (slpChains (respellState p) S)
        (routeRecipeDatum X p).cuts)) ((routeDeco X p).prog (respellState p))
      (routeMerged c.build (KeyRuns.compactDecoW (respellState p) (slpChains (respellState p) S)
        (routeRecipeDatum X p).cuts) (KeyRuns.phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X) c.build.turns origs).1 := by
  refine turnLettersNamed_of_letterNodes _ _ _ (fun off x hx => ?_)
    (routeFindSome_compactProg X hT hprobes typed hlabels hLC hS c.build)
  rcases mem_expandM_routeMerged_letters c.build _ _ (routeRail X) origs (build_words_zero c) off hx with
    ⟨w, b, s, e, y, hmem, u, hu, hux⟩ | ⟨τ, hτ, z, hz, hzx⟩
  · obtain ⟨q, hq, hn, hl⟩ := routePiece_letterNodes X hT hprobes typed hlabels hLC hS c.build origs horig off w b s e
      y hmem u hu
    have h1 : u.1 = x.1.1 := (congrArg Prod.fst hux :)
    have h2 : u.2.1 = x.1.2.1 := (congrArg Prod.snd hux :)
    exact ⟨q, hq, by rw [← h1]; exact hn, by rw [← h2]; exact hl⟩
  · obtain ⟨q, hq, hn, hl⟩ := hrun off τ hτ z hz
    have h1 : z.1.1 = x.1.1 := (congrArg Prod.fst hzx :)
    have h2 : z.1.2.1 = x.1.2.1 := (congrArg Prod.snd hzx :)
    exact ⟨q, hq, by rw [← h1]; exact hn, by rw [← h2]; exact hl⟩

/-- **A reference datum of the route rejected by `routeRefOff` has a label without a typing start**
(Lemmas 14.34, 14.36 and 14.37: the rails carry no start; the hypothesis `hunm` of `rwRailSlots`):
over a program whose letters read
by the values of a table carry the names of their labels (`TurnLettersNamed`), the datum is the typed copy of such a
letter (`turnLettersNamed_data`), whose label is on the rails and carries no typing start (`routeRail_unmarked`), at
the turn data of any expression over any word program. -/
theorem routeRefOff_unmarked {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hs : routeShapes X p) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a)
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (turns : List (ℕ × DecoSel (routeRd X) ℕ)) (Pc : DecoProgram)
    (hPcT : TurnLettersNamed Pc ((routeDeco X p).prog (respellState p)) turns) (ws : WordProgram)
    (c : CExpr (routeRd X).signature) (wp : CExpr (routeRd X).signature → List ℕ) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter), (routeTurnData Tl tl (routeEx X) ws hreaders₀ c turns Pc wp)[m]? =
        some (Sum.inl dl) → routeRefOff X Pc dl = false →
      (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1.find? (fun s => s.1 == dl.2.2.1) = none := by
  intro m dl hdm hoff
  obtain ⟨u, hul, -, hname, hnode⟩ := turnLettersNamed_data Tl (routeEx X).letterOf tl hreaders₀ hdual c hPcT m dl
    hdm
  have hrail : routeRail X (labelNodeLetter Pc u.2.1) = true := by
    rw [← hul]
    simpa [routeRefOff] using hoff
  rw [hul]
  exact routeRail_unmarked X hT hprobes typed hlabels hLC hs nodePorts nodeTurns nodeCarried Pc hname hnode hrail

/-- **The start of every reference slot of the typed oracle of the route off the rails is read at its start variable
at the expression with its ports moved by the reading of the typing starts** (Lemmas 14.34, 14.36 and 14.37; the
hypothesis `hstart` of `rwTurnValues`): at the compiled expression of the
decorated replay of the route with its ports moved to a word program carrying the same words, over a program whose
letters read by the values of a table carry the names of their labels (`TurnLettersNamed`), the labels of the reference
data off the rails are labels of typing starts (`routeTurnLabelsStarted`, from the live letters `hlive` and the recipe
letters `hrecipe`), the typing starts are reader variables of the sorts of their labels (`routeTypingMarks_kinds`) and
the letter of every reference datum has the sort of its label (`turnLettersNamed_data`, `labelSort_of_letterNames`):
`hstart_marks_mapAddr`. -/
theorem routeStarts_compact {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter) {readers : Fin (routeRd X).letters → ℕ}
    (hreaders : ∀ l a, RT.readerCount (Tl.lo l a) = readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a)
    {loT : Letter → Fin RT.letters} (hlo : ∀ x l, loT (tl x l) = Tl.lo l ((routeEx X).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (untyped : Fin RT.letters → Fin (routeRd X).letters)
    (hcount : ∀ a, (routeRd X).readerCount (untyped a) = RT.readerCount a)
    (slot0 : (a : Fin (routeRd X).letters) → Fin ((routeRd X).readerCount a)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0)
    (turns : List (ℕ × DecoSel (routeRd X) ℕ)) (Pc : DecoProgram)
    (hPcT : TurnLettersNamed Pc ((routeDeco X p).prog (respellState p)) turns)
    {ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool} (hc : (routeDecoExpr X p).PortsMoved (routeDecoWords X p) ws' f)
    (wp wp' : CExpr (routeRd X).signature → List ℕ)
    (hwp : ∀ e : CExpr (routeRd X).signature, e.PortsMoved (routeDecoWords X p) ws' f → wp' (e.mapAddr f) = wp e)
    {e : OExpr (routeRd X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (routeDecoWords X p) (routeDecoExpr X p) = some (⟨[], [], e⟩, ps))
    (hlive : ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData Tl tl (routeEx X) (routeDecoWords X p) hreaders₀ (routeDecoExpr X p) turns Pc wp)[m]? =
        some (Sum.inl dl) → ∃ u : DecoLetter, u.2.1 = dl.2.2.1 ∧ RouteLiveLetter X p u)
    (hrecipe : ∀ (vi : ℕ) (r : SymPlGH.Record.Direct.Expr), (CutGraph.vertexAt (respellState p) vi).1 = .inr r →
      ∀ t ∈ r.addresses, ∀ b : Bool,
      ∀ u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t) b,
        routeRail X u.1 = false →
        ∃ v' ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X))
          (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
          (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v').1, s.1 = u.2.1)
    {d : ℕ} {G : Type} [One G] (code : G ↪ Fin d) (natural : Fin (routeRd X).signature.coupons → H → Prop)
    (outP : CExpr (routeRd X).signature → H) (y : List (Fin d))
    (hy : RouteDom readers code natural outP ((routeDecoExpr X p).mapAddr f) y) (vals : ℕ → (routeRd X).Perms) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData Tl tl (routeEx X) ws' hreaders₀ ((routeDecoExpr X p).mapAddr f) turns Pc wp')[m]? =
        some (Sum.inl dl) → routeRefOff X Pc dl = true →
      (Tl.liftKinds 1 e).getD (ps.getD (turnStartVar (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1
          (routeTurnData Tl tl (routeEx X) ws' hreaders₀ ((routeDecoExpr X p).mapAddr f) turns Pc wp') m) 0) .unit =
          .reader (Tl.lo (routeStart Tl (routeEx X) ws' ((routeDecoExpr X p).mapAddr f)
              ((routeTypingMarks X p nodePorts nodeTurns nodeCarried).1, []) (labelDefault (routeEx X) Pc) dl.2.2.1).1
            (routeStart Tl (routeEx X) ws' ((routeDecoExpr X p).mapAddr f)
              ((routeTypingMarks X p nodePorts nodeTurns nodeCarried).1, []) (labelDefault (routeEx X) Pc)
                dl.2.2.1).2) ∧
        (y[turnStartVar (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1
            (routeTurnData Tl tl (routeEx X) ws' hreaders₀ ((routeDecoExpr X p).mapAddr f) turns Pc wp')
              m]?).map Fin.val =
          some ((marksReading (routeEx X).letterOf slot0 (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1 y
            vals).start dl.2.2.1 (untyped (loT dl.2.1))).val := by
  obtain ⟨hread, hkind⟩ := routeTypingMarks_kinds X hT hprobes typed hlabels hLC hpos letterCup nodePorts nodeTurns
    nodeCarried
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hsd := (routeDatumAt X (routeTyping X)).routeExpansion_letterSort_dual (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
  have hcov : TurnLabelsStarted
      (routeTurnData Tl tl (routeEx X) (routeDecoWords X p) hreaders₀ (routeDecoExpr X p) turns Pc wp)
      ((routeTypingMarks X p nodePorts nodeTurns nodeCarried).1, []) (fun dl => routeRefOff X Pc dl = true) :=
    fun m dl hdm hg => routeTurnLabelsStarted X hT hprobes typed hlabels hLC hshp nodePorts nodeTurns nodeCarried Tl tl
      hreaders₀ hdual turns Pc wp hPcT hlive hrecipe m dl hdm hg
  have hkind' : MarksKinds (labelSort (routeEx X) ((routeDeco X p).prog (respellState p))) (routeDecoExpr X p)
      ((routeTypingMarks X p nodePorts nodeTurns nodeCarried).1, []) := fun s hs a ha => hkind s hs a ha
  exact hstart_marks_mapAddr Tl (routeEx X) hreaders hreaders₀ tl hlo untyped hcount letterCup hpos slot0 hslot0
    (routeDecoExpr X p) (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1 (labelDefault (routeEx X) Pc)
    (labelSort (routeEx X) ((routeDeco X p).prog (respellState p))) hE turns Pc wp wp' hwp hc
    (fun dl => routeRefOff X Pc dl = true)
    (fun m dl hdm => by
      obtain ⟨u, hul, hut, -, hun⟩ := turnLettersNamed_data Tl (routeEx X).letterOf tl hreaders₀ hdual
        (routeDecoExpr X p) hPcT m dl hdm
      exact ⟨u, hul, hut, labelSort_of_letterNames (routeEx X) ((routeDeco X p).prog (respellState p)) hL.sorts hsd
        hun⟩)
    hcov hread hkind' code natural outP y hy vals

end Route

end SymPlGH.Record.Direct
