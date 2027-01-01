module

public import SymPlGH.Even.Direct.CompactPhiW
public import SymPlGH.Even.Direct.CompactProgLetters
public import SymPlGH.Even.Direct.CompactTerminal
public import SymPlGH.Even.Direct.Replay.ReplayDecoSorts
public import SymPlGH.Even.Direct.DecoProgramDepth
public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The letter nodes of the compressed program are named letter nodes of the decorated replay

See Lemma 14.34.

Every letter node of the compressed program with the pieces carries the name and the label of a letter node of the
compiled decorated replay, up to its orientation (`compactDecoW_letterNamed`, at the route
`routeCompactDecoW_letterNamed` and `routeCompactProg_letterNamed`):

* the slices of the pieces add no letter node (`lettersWithin_sliceRun`);
* a letter node of the compressed program is a letter node of the ribbon program or its dual, which the compiled
  decorated replay extends, or a fresh letter of an interval of copies or its dual (`compactDeco_letter`); a fresh
  letter is the letter at the key of its place, a letter node of the written recipe words with its name and its label
  (`key_node_cases`, `name_of_key`), which the compiled decorated replay extends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The images of the nodes of a straight-line program add no letter node**, from any state. -/
theorem lettersWithin_foldl_transStep (src : ℕ × ℕ × ℕ × ℕ) :
    ∀ (ns : List KNode) (st : DecoProgram × List ℕ), LettersWithin st.1 (ns.foldl (transStep src) st).1
  | [], _ => LettersWithin.refl _
  | n :: ns, st => by
    rw [List.foldl_cons]
    refine LettersWithin.trans ?_ (lettersWithin_foldl_transStep src ns _)
    cases n with
    | ports b => exact LettersWithin.refl _
    | reps b => exact LettersWithin.refl _
    | sub u k m => exact (lettersWithin_piece _ _ _ _).trans (lettersWithin_piece _ _ _ _)
    | cat u v => exact lettersWithin_push (LettersWithin.refl _) (fun _ e => DecoNode.noConfusion e)
    | dual u => exact lettersWithin_push (LettersWithin.refl _) (fun _ e => DecoNode.noConfusion e)
    | empty => exact LettersWithin.refl _

/-- **The slices of the pieces add no letter node to the compressed program.** -/
theorem lettersWithin_compactDecoW (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) :
    LettersWithin (compactDeco p C cuts) (compactDecoW p C cuts) :=
  lettersWithin_foldl_transStep (0, 0, 0, 0) _ (compactDeco p C cuts, _)

section Keys

variable {dd : MacroState → RecipeDatum} {p : MacroState}
  {key : MacroVertex → SymPlGH.Record.Direct.Expr → ℕ × ℕ → ℕ × Bool} {S : KeySLP}

/-- **A letter node of the written recipe words is a letter node of the compiled decorated replay.** -/
theorem letter_mem_prog_of_chains {u : Letter × StrandStart} (hu : DecoNode.letter u ∈ (derivedChains p (dd p)).1) :
    DecoNode.letter u ∈ compressDeco (derivedProg dd) wrapperAddr p := by
  obtain ⟨extra, he⟩ := ext_chains_prog dd p
  rw [he]
  exact List.mem_append_left _ hu

/-- **A letter node of the ribbon program is a letter node of the compiled decorated replay.** -/
theorem letter_mem_prog_of_ribbon {u : Letter × StrandStart} (hu : DecoNode.letter u ∈ ribbonProgram p) :
    DecoNode.letter u ∈ compressDeco (derivedProg dd) wrapperAddr p := by
  refine letter_mem_prog_of_chains (dd := dd) ?_
  obtain ⟨extra, he⟩ := (chainsInv_derived p (dd p)).ext
  rw [he]
  exact List.mem_append_left _ hu

/-- **A fresh letter of an interval of copies is the letter at the key of its place**: a letter node of the written
recipe words with its name and its label. -/
theorem fresh_letter_chains (hS : KeySLPOK p key S)
    (hF1 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      derivedWord dd p w = (Expr.posWord p.1.1 w).map fun x => keyLetter (derivedChains p (dd p)).1 (key v e x))
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    {t : Letter × StrandStart} (ht : t ∈ repFresh p S.2.1) :
    ∃ u, DecoNode.letter u ∈ (derivedChains p (dd p)).1 ∧ u.1.1 = t.1.1 ∧ u.2 = t.2 := by
  unfold repFresh at ht
  obtain ⟨r, hr, hr'⟩ := List.mem_flatMap.mp ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr'
  rw [List.mem_range] at hj
  obtain ⟨v, hv, e, he, hwe, hle, hk⟩ := hS.reps r hr
  have hi : r.2.1 + j < (p.1.1.word r.1).length := by omega
  have hkey := hk (r.2.1 + j) (by omega) (by omega)
  obtain ⟨⟨u, hu⟩, -⟩ := key_node_cases (dd := dd) hS hv he hwe hi
  obtain ⟨hn, hul⟩ := name_of_key hF1 hF4 hv he hwe hi hu
  refine ⟨u, DecoProgram.letter_mem_of_node hu, hn.symm, ?_⟩
  rw [hul, hkey]
  rfl

/-- **Every letter node of the compressed program with the pieces carries the name and the label of a letter node of
the compiled decorated replay** (Lemma 14.34): the ribbon letters and their duals lie in the replay, and a
fresh letter of an interval of copies, or its dual, is the letter at the key of its place (`fresh_letter_chains`). -/
theorem compactDecoW_letterNamed (hS : KeySLPOK p key S)
    (hF1 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      derivedWord dd p w = (Expr.posWord p.1.1 w).map fun x => keyLetter (derivedChains p (dd p)).1 (key v e x))
    (hF4 : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → ∀ w ∈ e.addresses,
      ((dd p).segs w).map Prod.fst = (Expr.posWord p.1.1 w).map fun x => (key v e x).1)
    (cuts : List (ℕ × ℕ)) {t : Letter × StrandStart} (ht : DecoNode.letter t ∈ compactDecoW p (slpChains p S) cuts) :
    ∃ o, DecoNode.letter ((t.1.1, o), t.2) ∈ compressDeco (derivedProg dd) wrapperAddr p := by
  have hfresh : ∀ t' ∈ repFresh p S.2.1,
      ∃ o, DecoNode.letter ((t'.1.1, o), t'.2) ∈ compressDeco (derivedProg dd) wrapperAddr p := by
    intro t' ht'
    obtain ⟨u, hu, hn, hl⟩ := fresh_letter_chains hS hF1 hF4 ht'
    refine ⟨u.1.2, ?_⟩
    rw [← hn, ← hl]
    exact letter_mem_prog_of_chains hu
  rcases compactDeco_letter p S cuts (lettersWithin_compactDecoW p (slpChains p S) cuts t ht) with
    h | ⟨t', ht', rfl⟩ | h | h
  · exact ⟨t.1.2, letter_mem_prog_of_ribbon h⟩
  · exact ⟨t'.1.2, letter_mem_prog_of_ribbon ht'⟩
  · exact hfresh t h
  · obtain ⟨t'', ht'', rfl⟩ := List.mem_map.mp h
    exact hfresh t'' ht''

end Keys

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every letter node of the compressed program of the route carries the name and the label of a letter node of the
decorated replay** (Lemma 14.34): at the respelled state of a typed terminal state with its owner labels and
label components, from a straight-line program of the keys of the recipe words. -/
theorem routeCompactDecoW_letterNamed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)) S)
    {t : Letter × StrandStart}
    (ht : DecoNode.letter t ∈
      compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) :
    ∃ o, DecoNode.letter ((t.1.1, o), t.2) ∈ (routeDeco X p).prog (respellState p) :=
  compactDecoW_letterNamed hS
    (fun _ hv _ hr _ hw => derivedWord_terminal (routeRail X) (routeTableSide X).NT
      (route_seg_facts X hT hprobes typed hlabels)
      (fun v hv r hr w hw => wordsOK_atom r ((routeDeco_laws X hT hprobes typed hlabels hLC).owners v hv r hr).1 w hw)
      hv hr hw)
    (fun _ hv _ hr _ hw => segs_terminal (route_seg_facts X hT hprobes typed hlabels).nodup
      (rkTerminal (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
      hv hr hw) _ ht

end Route

end KeyRuns

end SymPlGH.Record.Direct
