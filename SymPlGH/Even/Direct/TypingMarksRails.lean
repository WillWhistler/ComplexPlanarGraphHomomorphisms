module

public import SymPlGH.Even.Direct.TypingMarksTables
public import SymPlGH.Even.Direct.Replay.ReplayDecoSorts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions
public import SymPlGH.Even.Direct.Replay.ReplayLabelPassages
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts

/-!
# The typing starts of the route are off the rails

Lemma 14.34 (every strand `τ` of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`;
a letter at the entrance carries its start variable) and Lemma 14.37 (the two physical rails).

The letters of one label of the program of the decorated replay are one letter read in an orientation, the letter of
the label (`labelLetter`, `derivedDeco_letters`): the letter of its start below the fresh ribbon, the letter of the
node the label names above it. At the respelled terminal state of the route every start reads an old
letter or the letter `(0, false)`, off the rails (`routeRail_startLetter`); the label of a read is a start of the
drawing (`routeRail_readLabel`), and the label of a carried position off the rails is a start or names the node whose
letter the position reads (`routeRail_ownLabel`). So the typing starts of every vertex carry labels whose letters are
off the rails (`routeRail_vertexMarks`), and no typing start of the compiled respelled terminal state carries the label
of a letter node on the rails (`routeTypingMarks_offRails`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CutGraph (MemberRead)

/-! ## The labels of the starts -/

/-- A letter node read at its address: the letter of the node or its dual. -/
theorem decoWordAt_node_letter {P : DecoProgram} {a : ℕ} {l : Letter × (ℕ × ℕ)} (h : P.node a = .letter l)
    (b : Bool) : ∃ t, (decoWordAt P a b)[0]? = some t ∧ (t.1 = l.1 ∨ t.1 = dualLetter l.1) := by
  have hw : decoWordAt P a b = [orientedLetter P (a, b, b, 0)] := decoWordAt_of_letter (s := (a, b, b, 0)) h
  refine ⟨orientedLetter P (a, b, b, 0), by rw [hw]; rfl, ?_⟩
  unfold orientedLetter
  simp only [h]
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The starts read off the carried positions carry the labels of their positions or of their reads. -/
theorem mem_vertexMarksData {lab : ℕ × ℕ × Bool → ℕ × ℕ} {own : MemberRead → Bool}
    {rlab : StrandStart × (ℕ × ℕ × ℕ) → ℕ × ℕ} {keep : ℕ × ℕ → Bool} {C : List ((ℕ × ℕ × Bool) × ℕ)}
    {M : List MemberRead} {S : List (StrandStart × (ℕ × ℕ × ℕ))} {s : (ℕ × ℕ) × ℕ}
    (hmem : s ∈ vertexMarksData lab own rlab keep C M S) : (∃ c ∈ C, s.1 = lab c.1) ∨ ∃ st ∈ S, s.1 = rlab st := by
  unfold vertexMarksData marksOfData readsOfData at hmem
  rcases List.mem_append.mp hmem with h | h
  · obtain ⟨cm, hcm, he⟩ := List.mem_filterMap.mp h
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      exact Or.inl ⟨cm.1, List.mem_of_mem_take (List.of_mem_zip hcm).1, rfl⟩
    · exact absurd he (by simp)
  · obtain ⟨sc, hsc, he⟩ := List.mem_filterMap.mp h
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      exact Or.inr ⟨sc.1, (List.of_mem_zip hsc).1, rfl⟩
    · exact absurd he (by simp)

/-! ## At the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The letters `(0, b)` are off the rails**: they are old letters. -/
theorem routeRail_zero (b : Bool) : routeRail X (0, b) = false := by
  have h := routeOldLetters_pos X
  simp only [routeRail, decide_eq_false_iff_not]
  omega

variable {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
  (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
  (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
  (hs : routeShapes X p)

include hT hprobes in
/-- **Every start of the respelled terminal state reads a letter off the rails** (Lemma 14.34): the
letter of the drawing
at the first place of its label, an old letter, read in an orientation, or the letter `(0, false)`. -/
theorem routeRail_startLetter (lab : ℕ × ℕ) : routeRail X (startLetter (respellState p) lab) = false := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  unfold startLetter
  split
  · exact routeRail_zero false
  · rename_i r hr
    have hr' : (drawingStarts (respellState p)).find?
        (fun r => decide (positionLabel (respellState p) r = some lab)) = some r := hr
    obtain ⟨he, hj⟩ := mem_drawingStarts.mp (List.mem_of_find?_eq_some hr')
    have hold : routeRail X ((macroWord (respellState p).1 r.1)[r.2]) = false :=
      routeRail_old X _ (hT'.oldLetters _ he _ (List.getElem_mem hj))
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    split_ifs
    · exact hold
    · exact hold

include hT hprobes in
/-- **A label below the fresh ribbon of the respelled terminal state has its letter off the rails.** -/
theorem routeRail_labelLetter_lt (P : DecoProgram) {lab : ℕ × ℕ} (h : lab.1 < freshRibbon (respellState p)) :
    routeRail X (labelLetter (respellState p) P lab) = false := by
  simp only [labelLetter, h, ↓reduceIte]
  exact routeRail_startLetter hT hprobes lab

include hT hprobes in
/-- **The label of a read has its letter off the rails**: the label of the place of its start is a start of the
drawing. -/
theorem routeRail_readLabel (P : DecoProgram) (st : StrandStart × (ℕ × ℕ × ℕ)) :
    routeRail X (labelLetter (respellState p) P (readLabel (respellState p) st)) = false := by
  refine routeRail_labelLetter_lt hT hprobes P ?_
  unfold readLabel
  cases h : positionLabel (respellState p) st.1 with
  | none => exact Nat.succ_pos _
  | some l => exact lt_freshRibbon (positionLabel_mem_strands h)

include hT hprobes in
/-- **The label of a carried position off the rails has its letter off the rails**: below the fresh ribbon a start;
above it the node of the position, whose letter the position reads. -/
theorem routeRail_ownLabel {pos : ℕ × ℕ × Bool} (hoff : CutGraph.RouteOff X p pos) :
    routeRail X (labelLetter (respellState p) ((routeDeco X p).prog (respellState p))
      (ownLabel (respellState p) pos)) = false := by
  obtain ⟨a, i, b⟩ := pos
  have hfr : 0 < freshRibbon (respellState p) := Nat.succ_pos _
  unfold ownLabel
  dsimp only
  split_ifs with hi
  · subst hi
    unfold nodeLabel
    split_ifs with ha
    · refine routeRail_labelLetter_lt hT hprobes _ ?_
      split
      · rename_i t ht
        exact lt_freshRibbon (letterNodes_realProgram _ t (DecoProgram.letter_mem_of_node ht)).2
      · exact hfr
    · simp only [labelLetter, lt_irrefl, ↓reduceIte]
      split
      · rename_i l hl
        obtain ⟨t, ht, ht1⟩ := decoWordAt_node_letter hl b
        have h0 : routeRail X t.1 = false := by
          have h1 : ((decoWordAt ((routeDeco X p).prog (respellState p)) a b)[0]?).all
              (fun t => !routeRail X t.1) = true := hoff
          rw [ht] at h1
          simpa using h1
        rcases ht1 with h | h
        · rwa [h] at h0
        · rwa [h, routeRail_dual] at h0
      · exact routeRail_zero false
  · exact routeRail_labelLetter_lt hT hprobes _ (lab := (0, 0)) hfr

include hT hprobes typed hlabels hLC hs in
open Classical in
/-- **The typing starts of every vertex of the respelled terminal state carry labels whose letters are off the
rails** (Lemma 14.34): its own starts the labels of its carried positions, off the rails, its reads the labels
of starts of the drawing. -/
theorem routeRail_vertexMarks {K : Type} [Field K] [StarRing K]
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K) {vi : ℕ}
    (hvi : vi < (respellState p).1.2.2.length) :
    ∀ s ∈ (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p) (respellState p)
        (CutGraph.vertexAt (respellState p) vi)).1,
      routeRail X (labelLetter (respellState p) ((routeDeco X p).prog (respellState p)) s.1) = false := by
  intro s hs'
  rw [routeTypingMarks_vertex hT hprobes typed hlabels hLC hs X' T'
    (legB := fun e => decide (CutGraph.LegStart (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p) e))
    (cutB := fun x => decide (x ∈ circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p)))
    (keepF := fun lab => !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (fun _ => decide_eq_true_iff) (fun _ => decide_eq_true_iff) (fun _ _ => rfl) hvi] at hs'
  rcases mem_vertexMarksData hs' with ⟨c, hc, he⟩ | ⟨st, -, he⟩
  · rw [he]
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hc
    have hSeg := (CutGraph.baseFacts_route X hT hprobes typed hlabels hLC).segs
    exact routeRail_ownLabel hT hprobes (CutGraph.routeOff_nodeCarried hT hprobes hSeg typed hs X' T' hvi e he')
  · rw [he]
    exact routeRail_readLabel hT hprobes _ st

include hT hprobes typed hlabels hLC hs in
/-- **No typing start of the route carries the label of a rail** (Lemmas 14.34 and 14.37): no start of
the compiled respelled terminal state with the typing starts of its vertices carries the label of a letter node on the
rails of the program of the decorated replay. The label of a start is that of a start of a vertex, whose letter is off
the rails, and every letter node of the label carries that letter or its dual. -/
theorem routeTypingMarks_offRails {K : Type} [Field K] [StarRing K]
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K)
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    ∀ s ∈ (finalM X' (routeTableSide X).NT T' (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts
        nodeTurns nodeCarried (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p)) (respellState p)).2.1,
      ∀ l : Letter × (ℕ × ℕ), DecoNode.letter l ∈ (routeDeco X p).prog (respellState p) →
        routeRail X l.1 = true → s.1 ≠ l.2 := by
  intro s hs' l hl hrail hsl
  -- the label of the start is the label of a start of a vertex
  have hm : s.1 ∈ marksLabels (finalM X' (routeTableSide X).NT T' (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf
      (routeDeco X p).entOf nodePorts nodeTurns nodeCarried
      (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p)) (respellState p)).2 :=
    List.mem_append_left _ (List.mem_map.mpr ⟨s, hs', rfl⟩)
  unfold finalM at hm
  have hlab := (labels_eliminateM _ _ _ _ _ _).mem_iff.mp ((labels_closeNodesM _ _).mem_iff.mp hm)
  obtain ⟨n, hn, hln⟩ := List.mem_flatMap.mp hlab
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFromM _ _ _ _ _ _ _ _ _ _ _ _ 0 _ n hn
  obtain ⟨vi, hvi, rfl⟩ := List.getElem_of_mem hv
  simp only [marksLabels, CutGraph.decoTypingNodeMarks_turns, List.map_nil, List.append_nil, List.mem_map] at hln
  obtain ⟨s', hs'', hs1⟩ := hln
  rw [← CutGraph.vertexAt_eq _ hvi] at hs''
  have h1 := routeRail_vertexMarks hT hprobes typed hlabels hLC hs X' T' hvi s' hs''
  rw [hs1, hsl] at h1
  -- every letter node of the label carries the letter of the label or its dual
  have hL : l.1 = labelLetter (respellState p) ((routeDeco X p).prog (respellState p)) l.2 ∨
      l.1 = dualLetter (labelLetter (respellState p) ((routeDeco X p).prog (respellState p)) l.2) :=
    derivedDeco_letters _ _ _ _ _ _ _ _ _ _ (routeRecipeDatum_laws X hT hprobes typed hlabels hLC).recipes l hl
  rcases hL with h | h
  · rw [h, h1] at hrail
    exact Bool.false_ne_true hrail
  · rw [h, routeRail_dual, h1] at hrail
    exact Bool.false_ne_true hrail

end Route

end SymPlGH.Record.Direct
