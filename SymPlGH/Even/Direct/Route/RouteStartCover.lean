module

public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.NodeStartedMarks
public import SymPlGH.Even.Direct.TypingMarksRoute
public import SymPlGH.Even.Direct.LabelsCoveredNodes
public import SymPlGH.Even.Direct.LabelsCoveredReads
public import SymPlGH.Even.Direct.CarriedCover
public import SymPlGH.Even.Direct.Replay.ReplayReadingAt
public import SymPlGH.Even.Direct.Route.RouteLabelLetters

/-!
# The labels of the letters of the ribbons of the route are labels of typing starts

Lemmas 14.34 and 14.37: every strand of the expansion (Lemma 14.23) has a chosen start, at an end or at a cut of a
circle, with a variable `x_τ`; of several starts of one strand one is chosen.

The label of a start of a node of the respelled terminal state of the route is the label of a typing start of some
node (`routeTypingMarks_of_nodeMarks`): a label no node starts keeps its reads, and a label some node starts is the
label of an own start of a node (`routeNodeStarted_iff_startMarks`), which lies below the variables of the reads of the
node (`routeOwnStarts_below`). The labels of the starts of the nodes are labels of the starts of the compiled state at
variables (`mem_finalM_of_vertexMarks`), so the label of a start of a node is the label of a typing start of the
compiled state (`routeStarted_of_nodeMarks`). Every letter of the ribbon of a port of a node carries the label of a
place of the drawing, read at a node (`routeRibbonLetters_nodeMarks`); hence its label is the label of a typing start
of the compiled state (`routeRibbonLetters_started`).

A letter of the program with the label of a reference datum off the rails (`routeRefOff`) is off the rails
(`routeRail_of_labelNodeLetter`). So when every reference datum carries the label of a live letter, a letter of a
ribbon or of a word of an owner (`RouteLiveLetter`), and the letters of the words of the owners off the rails carry
labels of starts of nodes, the label of every reference datum off the rails is the label of a typing start
(`routeTurnLabelsStarted`), the hypothesis `hcov` of `routeStartFacts`; with it, `routeStartFacts_live`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The starts of the nodes among the starts of the compiled state -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks)

/-- **The label of a start of a node is the label of a start of the compiled state at a variable**, when no node starts
a strand at a turn slot: the labels of the starts of the nodes are those of the compiled state
(`mem_marksLabels_finalM`), which starts none at a turn slot (`finalM_turnMarks`). -/
theorem mem_finalM_of_vertexMarks (p : MacroState) (hmk : ∀ v ∈ p.1.2.2, (nodeMarks p v).2 = [])
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {s : (ℕ × ℕ) × ℕ} (hs : s ∈ (nodeMarks p v).1) :
    s.1 ∈ (finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried nodeMarks
      p).2.1.map Prod.fst := by
  obtain ⟨n, hn, hn2⟩ := marks_mem_nodesFromM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried
    nodeMarks p 0 p.1.2.2 v hv
  have hl : s.1 ∈ allLabels (stateNodesM X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried nodeMarks
      p) := by
    unfold allLabels stateNodesM
    refine List.mem_flatMap.mpr ⟨n, hn, ?_⟩
    rw [hn2, marksLabels]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have h := mem_marksLabels_finalM X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried
    nodeMarks p hl
  rw [marksLabels, finalM_turnMarks X NT T progOf addrOf raOf capOf segsOf entOf nodePorts nodeTurns nodeCarried
    nodeMarks p hmk, List.map_nil, List.append_nil] at h
  exact h

end Final

/-! ## The typing starts of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open Classical in
/-- **The own starts of a node of the respelled terminal state of the route lie below the variables of its reads**
(Lemma 14.34): at an owner and at a coupon node, from the facts of their starts (`ownerMarkFacts_route`,
`couponMarkFacts_route`; `ownStarts_owner`, `ownStarts_coupon`). -/
theorem routeOwnStarts_below {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) :
    ∀ m ∈ nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v,
      m.2 < nodeReadsBaseF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (respellState p) v := by
  obtain ⟨vi, hvi, hvv⟩ := List.getElem_of_mem hv
  have hva : CutGraph.vertexAt (respellState p) vi = v := by
    rw [← hvv]
    unfold CutGraph.vertexAt
    rw [List.getD_eq_getElem _ _ hvi]
  subst hva
  have hB0 := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  cases hk : (CutGraph.vertexAt (respellState p) vi).1 with
  | inl l =>
      exact (ownStarts_coupon (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) (respellState p)
        (legB := fun _ => false) (cutB := fun _ => false) hk
        (couponMarkFacts_route hT hprobes typed hlabels hLC (routeTable X (routeTyping X)) hvi hk)).2.2
  | inr r =>
      exact (ownStarts_owner (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) (respellState p)
        (couponB := fun _ _ _ => false)
        (legB := fun s => decide (CutGraph.LegStart (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
          (respellState p) s))
        (cutB := fun x => decide (x ∈ circleCuts (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
          (respellState p)))
        (fun _ => decide_eq_true_iff) (fun _ => decide_eq_true_iff) hB0.segs.nodup hvi hk
        (ownerMarkFacts_route hT hprobes typed hlabels hLC hshp hvi hk)).2.2

/-- **The label of a start of a node of the respelled terminal state of the route is the label of a typing start of a
node** (Lemmas 14.34 and 14.37; one start of a strand is chosen): a label no node starts keeps the start, and a label
some node starts is the label of an own start of a node (`routeNodeStarted_iff_startMarks`), which lies below the
variables of the reads of the node (`routeOwnStarts_below`), so the typing starts keep it. -/
theorem routeTypingMarks_of_nodeMarks {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) {lab : ℕ × ℕ}
    (h : ∃ v ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
      (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v).1, s.1 = lab) :
    ∃ v ∈ (respellState p).1.2.2, ∃ s ∈ (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p) (respellState p) v).1, s.1 = lab := by
  obtain ⟨v, hv, s, hs, hsl⟩ := h
  by_cases hst : (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab
  · obtain ⟨v', hv', m, hm, hml⟩ := (routeNodeStarted_iff_startMarks X hT hprobes typed hlabels hLC lab).mp hst
    refine ⟨v', hv', m, ?_, hml⟩
    unfold decoTypingNodeMarks
    refine mem_typingMarks.mpr ⟨?_, Or.inl (routeOwnStarts_below X hT hprobes typed hlabels hLC hshp hv' m hm)⟩
    rw [nodeMarksOfF_split]
    exact List.mem_append_left _ hm
  · refine ⟨v, hv, s, ?_, hsl⟩
    unfold decoTypingNodeMarks
    refine mem_typingMarks.mpr ⟨hs, Or.inr ?_⟩
    rw [hsl]
    simp [hst]

/-- **The label of a start of a node of the respelled terminal state of the route is the label of a typing start of
the compiled state** (Lemma 14.34): it is the label of a typing start of a node
(`routeTypingMarks_of_nodeMarks`), and the typing starts of the nodes, none at a turn slot, are among the typing
starts of the compiled state (`mem_finalM_of_vertexMarks`). -/
theorem routeStarted_of_nodeMarks {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) {lab : ℕ × ℕ}
    (h : ∃ v ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
      (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v).1, s.1 = lab) :
    lab ∈ (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1.map Prod.fst := by
  obtain ⟨v, hv, s, hs, rfl⟩ := routeTypingMarks_of_nodeMarks X hT hprobes typed hlabels hLC hshp h
  exact mem_finalM_of_vertexMarks (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
    (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts
    nodeTurns nodeCarried (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (respellState p)
    (fun v _ => nodeMarksOfF_turns (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
      (routeDeco X p).memOf (respellState p) v) hv hs

/-- **Every letter of the ribbon of a port of a node of the respelled terminal state of the route carries the label of
a start of a node** (Lemma 14.34): read in the opposite orientation it is a letter of the segments of the port
(`RibbonSegs`), so it carries the label of a place of the drawing (`portLetter_label`), read at a node
(`exists_readsMarks_label`, `readsMarks_label_mem`). -/
theorem routeRibbonLetters_nodeMarks {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {e : ℕ × Bool} (he : e ∈ v.2) (b : Bool) {u : DecoLetter}
    (hu : u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).addrOf (respellState p) e.1) b) :
    ∃ v' ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
      (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v').1, s.1 = u.2.1 := by
  have hlaws := routeDeco_laws X hT hprobes typed hlabels hLC
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hq : e.1 ∈ (respellState p).1.2.1.map Prod.fst := hT'.wellFormed.ports v hv e he
  have hseg := hlaws.ribbons v hv e he
  -- read in the opposite orientation, the letter is a letter of the segments of the port
  have hmem : u ∈ segDecoWord ((routeDeco X p).prog (respellState p))
      (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p)) (e.1, !b)) := by
    cases b with
    | false =>
        rw [show portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
            (e.1, !false) = dualSegs ((routeDeco X p).segsAt (respellState p)
              ((routeDeco X p).addrOf (respellState p) e.1)) from rfl, segDecoWord_dualSegs, hseg]
        simpa only [decoWordAt, Bool.false_eq_true, ↓reduceIte] using hu
    | true =>
        rw [show portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))
            (e.1, !true) = (routeDeco X p).segsAt (respellState p)
              ((routeDeco X p).addrOf (respellState p) e.1) from rfl, hseg]
        simpa only [decoWordAt, ↓reduceIte] using hu
  obtain ⟨s, hs, hsl⟩ := portLetter_label (fun p' => derivedProg_eq _ p') hT'.history
    ((routeDeco X p).segsAt (respellState p)) (q := (e.1, !b)) hq hseg hmem
  obtain ⟨v', hv', m, hm, hml⟩ := exists_readsMarks_label (fun p' => derivedProg_eq _ p') hT'.opposite
    (readEnd ((routeDeco X p).prog (respellState p))) (fun _ => 0) hs hsl
  obtain ⟨s', hs', hsl'⟩ := readsMarks_label_mem (routeTableSide X).NT (routeTable X (routeTyping X))
    (routeDeco X p).progOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
    (routeDeco X p).memOf (respellState p) v' 0 hm
  exact ⟨v', hv', s', hs', hsl'.trans hml⟩

/-- **Every letter of the ribbon of a port of a node of the respelled terminal state of the route carries the label of
a typing start of the compiled state** (Lemma 14.34): it carries the label of a start of a node
(`routeRibbonLetters_nodeMarks`, `routeStarted_of_nodeMarks`). -/
theorem routeRibbonLetters_started {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {e : ℕ × Bool} (he : e ∈ v.2) (b : Bool) {u : DecoLetter}
    (hu : u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).addrOf (respellState p) e.1) b) :
    u.2.1 ∈ (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1.map Prod.fst :=
  routeStarted_of_nodeMarks X hT hprobes typed hlabels hLC hshp nodePorts nodeTurns nodeCarried
    (routeRibbonLetters_nodeMarks X hT hprobes typed hlabels hLC hv he b hu)

/-- **A letter of the program with a label whose letter in `Pc` is off the rails is off the rails**
(Lemmas 14.36 and 14.37):
when the letter of the label in `Pc` (`labelNodeLetter`) has the name of a letter node of the program with the label,
the letter nodes of one label of the program carry one letter up to the dual (`derivedDeco_labelLetters`), and the
rails are read off the names. -/
theorem routeRail_of_labelNodeLetter {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (Pc : DecoProgram) {lab : ℕ × ℕ} {n : ℕ} (hn : (labelNodeLetter Pc lab).1 = n) {o : Bool}
    (hnode : DecoNode.letter ((n, o), lab) ∈ (routeDeco X p).prog (respellState p))
    (hoff : routeRail X (labelNodeLetter Pc lab) = false) {w : ℕ} {b : Bool} {u : DecoLetter}
    (hu : u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) w b) (hul : u.2.1 = lab) :
    routeRail X u.1 = false := by
  obtain ⟨q, hq, hqu, hql⟩ := exists_letterNode_of_mem_decoWordAt hu
  have hLL := derivedDeco_labelLetters _ _ _ _ _ _ _ _ _ _
    (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes _ _ hnode hq (hul.symm.trans hql)
  have hqn : q.1.1 = n := by
    rcases hLL with h | h
    · rw [h]
    · rw [h]
  have hu1 : u.1.1 = q.1.1 := by
    rcases hqu with h | h
    · rw [h]
    · rw [h]
  have e : routeRail X u.1 = routeRail X (labelNodeLetter Pc lab) := by
    simp only [routeRail, hu1.trans hqn, hn]
  rw [e]
  exact hoff

/-- **The live letters of the respelled state of the route** (Lemma 14.37; every segment of a recipe word references a
ribbon interval forward or in reversed dual order, or starts a fresh letter): the letters, in either
orientation, of the ribbons of the ports of the nodes and of the words of the owner recipes. -/
def RouteLiveLetter (p : MacroState) (u : DecoLetter) : Prop :=
  (∃ v ∈ (respellState p).1.2.2, ∃ e ∈ v.2, ∃ b : Bool,
    u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).addrOf (respellState p) e.1) b) ∨
  ∃ (vi : ℕ) (r : SymPlGH.Record.Direct.Expr), (CutGraph.vertexAt (respellState p) vi).1 = .inr r ∧
    ∃ t ∈ r.addresses, ∃ b : Bool,
      u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t) b

/-- **The labels of the reference data of the route off the rails are labels of typing starts**
(Lemmas 14.34, 14.36 and 14.37): when every reference datum carries the label of a live letter (`RouteLiveLetter`), the
letters of the words of the owners off the rails carry labels of starts of nodes, and the letters read by the values of
the table carry the names of their labels (`TurnLettersNamed`): a letter of a ribbon carries the label of a typing start
(`routeRibbonLetters_started`), and a letter of a word of an owner with the label of a reference datum that
`routeRefOff` accepts is off the rails (`routeRail_of_labelNodeLetter`), so it carries the label of a start of a node,
the label of a typing start (`routeStarted_of_nodeMarks`). -/
theorem routeTurnLabelsStarted {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H) (tl : Letter → H → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a)
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (turns : List (ℕ × DecoSel (routeRd X) ℕ)) (Pc : DecoProgram) (wp : CExpr (routeRd X).signature → List ℕ)
    (hPcT : TurnLettersNamed Pc ((routeDeco X p).prog (respellState p)) turns)
    (hlive : ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData Tl tl (routeEx X) (routeDecoWords X p) hreaders₀ (routeDecoExpr X p) turns Pc wp)[m]? =
        some (Sum.inl dl) → ∃ u : DecoLetter, u.2.1 = dl.2.2.1 ∧ RouteLiveLetter X p u)
    (hrecipe : ∀ (vi : ℕ) (r : SymPlGH.Record.Direct.Expr), (CutGraph.vertexAt (respellState p) vi).1 = .inr r →
      ∀ t ∈ r.addresses, ∀ b : Bool,
      ∀ u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t) b,
        routeRail X u.1 = false →
        ∃ v' ∈ (respellState p).1.2.2, ∃ s ∈ (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X))
          (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
          (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v').1, s.1 = u.2.1) :
    TurnLabelsStarted
      (routeTurnData Tl tl (routeEx X) (routeDecoWords X p) hreaders₀ (routeDecoExpr X p) turns Pc wp)
      (routeTypingMarks X p nodePorts nodeTurns nodeCarried) fun dl => routeRefOff X Pc dl = true := by
  intro m dl hdm hoff
  obtain ⟨u, hul, hlu⟩ := hlive m dl hdm
  rw [← hul]
  rcases hlu with ⟨v, hv, e, he, b, hu⟩ | ⟨vi, r, hr, t, ht, b, hu⟩
  · exact routeRibbonLetters_started X hT hprobes typed hlabels hLC hshp nodePorts nodeTurns nodeCarried hv he b hu
  · obtain ⟨u', hlab', -, hname, o, hnode⟩ := turnLettersNamed_data Tl (routeEx X).letterOf tl hreaders₀ hdual
      (routeDecoExpr X p) hPcT m dl hdm
    have hoff' : routeRail X (labelNodeLetter Pc dl.2.2.1) = false := by
      simpa [routeRefOff] using hoff
    rw [hlab'] at hoff'
    have hrail := routeRail_of_labelNodeLetter X hT hprobes typed hlabels hLC Pc hname hnode hoff' hu
      (hul.trans hlab')
    exact routeStarted_of_nodeMarks X hT hprobes typed hlabels hLC hshp nodePorts nodeTurns nodeCarried
      (hrecipe vi r hr t ht b u hu hrail)

end Route

end SymPlGH.Record.Direct
