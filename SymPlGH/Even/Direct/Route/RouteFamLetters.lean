module

public import SymPlGH.Even.Direct.CompactLetterNodes
public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.TypingMarksRails
public import SymPlGH.Even.Direct.Route.RouteTurnLetters
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteMergedBuild

/-!
# The letter nodes of the compressed program of the route

Lemmas 14.34 and 14.35 (the physical rails have no starts of their own), Lemma 14.34 (the access to the word program)
and Lemma 14.37.

At the respelled terminal state of the route the compressed program with the pieces and the decorated replay carry the
same labels with the same names:

* every letter node of the decorated replay is, up to the dual, a letter node of the compressed program with its label
  (`routeProg_carried`): the compressed program finds the first letter node of the label of the replay
  (`routeCompact_findSome_label`), and the letter nodes of one label of the replay carry one name
  (`routeReplay_name_eq`);
* every letter node of the compressed program carries the name and the label of a letter node of the replay
  (`routeCompactDecoW_letterNamed`).

So the facts of the letter nodes of the replay hold at the compressed program, the program of the merged values of the
walks of the route: the letters read at the nodes of the slices of the runs of the cut graph are letters of letter
nodes of the compressed program (`routeFam_hreadRun`), no typing start carries the label of a rail letter node of it
(`routeFam_hαN`), and its letter nodes of one label carry one letter up to the dual (`routeFam_hLL`): the hypotheses
`hreadRun`, `hαN`, `hLL` of `routeTypedMerged_build` at the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "CRT[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  CutGraph.cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

/-- **The rails of the route are read off the names of the letters.** -/
theorem routeRail_of_name {x y : Letter} (h : x.1 = y.1) : routeRail X x = routeRail X y := by
  simp only [routeRail, h]

/-- Two letters with one name are equal up to the dual. -/
theorem eq_or_dualLetter_of_name {x y : Letter} (h : x.1 = y.1) : x = y ∨ x = dualLetter y := by
  obtain ⟨n, b⟩ := x
  obtain ⟨m, b'⟩ := y
  simp only at h
  subst h
  cases b <;> cases b' <;> simp [dualLetter]

/-- **Every letter node of the decorated replay of the route is, up to the dual, a letter node of the compressed
program with the pieces with its label** (Lemma 14.34): the compressed program finds a letter node of the
label of a letter node of the replay with the name the replay finds there (`routeCompact_findSome_label`), the name of
every letter node of the label in the replay (`routeReplay_name_eq`), and the slice nodes come after the compressed
program (`compactDecoW_prefix`). -/
theorem routeProg_carried {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    {t : Letter × (ℕ × ℕ)} (ht : DecoNode.letter t ∈ (routeDeco X p).prog (respellState p)) :
    ∃ t' : Letter × (ℕ × ℕ), DecoNode.letter t' ∈ PCW[p, S] ∧ (t.1 = t'.1 ∨ t.1 = dualLetter t'.1) ∧ t.2 = t'.2 := by
  cases hf : ((routeDeco X p).prog (respellState p)).findSome? (nodeLetterAt t.2) with
  | none =>
      have h0 := List.findSome?_eq_none_iff.mp hf (DecoNode.letter t) ht
      simp [nodeLetterAt] at h0
  | some n =>
      -- the replay finds the name of `t` at its label
      obtain ⟨y, hy, hfy⟩ := List.exists_of_findSome?_eq_some hf
      have hyn : ∃ u : Letter × (ℕ × ℕ), y = DecoNode.letter u ∧ u.2 = t.2 ∧ u.1.1 = n := by
        cases y <;> simp [nodeLetterAt] at hfy
        exact ⟨_, rfl, hfy.1, hfy.2⟩
      obtain ⟨u, rfl, hul, hun⟩ := hyn
      have htn : t.1.1 = n := by
        rw [← hun]
        exact routeReplay_name_eq X hT hprobes typed hlabels hLC hy ht hul
      -- the compressed program finds a letter node of the label with that name
      rw [routeCompact_findSome_label X hT hprobes typed hlabels hLC hS t.2] at hf
      obtain ⟨z, hz, hfz⟩ := List.exists_of_findSome?_eq_some hf
      have hzn : ∃ v : Letter × (ℕ × ℕ), z = DecoNode.letter v ∧ v.2 = t.2 ∧ v.1.1 = n := by
        cases z <;> simp [nodeLetterAt] at hfz
        exact ⟨_, rfl, hfz.1, hfz.2⟩
      obtain ⟨v, rfl, hvl, hvn⟩ := hzn
      have hC := routeChainsOK X hT hprobes typed hlabels hLC hS
      obtain ⟨extra, he⟩ := (compactDecoW_prefix (respellState p) (slpChains (respellState p) S)
        (routeRecipeDatum X p).cuts fun e he => (hC.2.2 e he).1).1
      refine ⟨v, ?_, eq_or_dualLetter_of_name (htn.trans hvn.symm), hvl.symm⟩
      rw [he]
      exact List.mem_append_left _ hz

/-- **The letters read at the nodes of the slices of the runs of the cut graph of the route are letters of letter nodes
of the compressed program with the pieces** (Lemma 14.34; the hypothesis `hreadRun` of `routeTypedMerged_build` at the
route): letters of letter nodes of the decorated replay up to the dual (`runNode_letterNodes`), which the compressed
program carries (`routeProg_carried`). -/
theorem routeFam_hreadRun {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CutGraph.CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : CutGraph.StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : CutGraph.ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) :
    ∀ (j : ℕ) (b : Bool), (CRT[p, hpos, TP, ss, rd]).RunNode j →
      ∀ u ∈ decoWordAt (CRT[p, hpos, TP, ss, rd]).build.extra j b,
        ∃ p' : Letter × (ℕ × ℕ), DecoNode.letter p' ∈ PCW[p, S] ∧ (u.1 = p'.1 ∨ u.1 = dualLetter p'.1) ∧
          u.2.1 = p'.2 := by
  intro j b hj u hu
  have hT' := respellState_terminal TT p hT hprobes
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := CutGraph.startsFacts_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (CutGraph.vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (CutGraph.vertexAt_mem _ hv) hr ha
  obtain ⟨q₁, hq₁, hu₁, hl₁⟩ := CutGraph.runNode_letterNodes (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X)
    hpos TLab CO (routeChartL TT) LO TS (routeRail X) (respellState p) hB
    (CutGraph.cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos)
    (CutGraph.partnersClosed_route X hT hprobes typed hlabels hLC) hSF.ports hSF.rails
    (CutGraph.portsOff_route X hT') hseg TP hss hrd j b hj u hu
  obtain ⟨t', ht', h1, h2⟩ := routeProg_carried X hT hprobes typed hlabels hLC hS hq₁
  exact ⟨t', ht', CutGraph.eq_or_dualLetter_trans hu₁ h1, hl₁.trans h2⟩

/-- **No typing start of the route carries the label of a rail letter node of the compressed program with the
pieces** (Lemmas 14.35 and 14.37; the hypothesis `hαN` of `routeTypedMerged_build` at the route): such a letter node
carries the name and the label of a letter node of the decorated replay (`routeCompactDecoW_letterNamed`), on the
rails with it, whose label no typing start carries (`routeTypingMarks_offRails`). -/
theorem routeFam_hαN {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) :
    ∀ s ∈ routeFamMarks X p, ∀ l : Letter × (ℕ × ℕ), DecoNode.letter l ∈ PCW[p, S] → routeRail X l.1 = true →
      s.1 ≠ l.2 := by
  intro s hs l hl hrail
  obtain ⟨o, ho⟩ := routeCompactDecoW_letterNamed X hT hprobes typed hlabels hLC hS hl
  exact routeTypingMarks_offRails hT hprobes typed hlabels hLC hshp (routeEx X) TT (fun _ _ => []) (fun _ _ => [])
    (fun _ _ => []) s hs ((l.1.1, o), l.2) ho ((routeRail_of_name X rfl).trans hrail)

/-- **The letter nodes of one label of the compressed program with the pieces of the route carry one letter up to
the dual** (Lemma 14.34; the hypothesis `hLL` of `routeTypedMerged_build` at the route): they carry the names and the
labels of letter nodes of the decorated replay (`routeCompactDecoW_letterNamed`), whose letter nodes of one label carry
one name (`routeReplay_name_eq`). -/
theorem routeFam_hLL {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) :
    ∀ l l' : Letter × (ℕ × ℕ), DecoNode.letter l ∈ PCW[p, S] → DecoNode.letter l' ∈ PCW[p, S] → l.2 = l'.2 →
      l'.1 = l.1 ∨ l'.1 = dualLetter l.1 := by
  intro l l' hl hl' e
  obtain ⟨o, ho⟩ := routeCompactDecoW_letterNamed X hT hprobes typed hlabels hLC hS hl
  obtain ⟨o', ho'⟩ := routeCompactDecoW_letterNamed X hT hprobes typed hlabels hLC hS hl'
  exact eq_or_dualLetter_of_name (routeReplay_name_eq X hT hprobes typed hlabels hLC (t := ((l.1.1, o), l.2))
    (t' := ((l'.1.1, o'), l'.2)) ho ho' e)

end Route

end SymPlGH.Record.Direct
