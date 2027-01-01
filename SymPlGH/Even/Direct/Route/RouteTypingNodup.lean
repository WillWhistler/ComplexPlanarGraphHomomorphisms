module

public import SymPlGH.Even.Direct.FinalStartMarks
public import SymPlGH.Even.Direct.Route.RouteStartCover
public import SymPlGH.Even.Direct.TypingMarksTables
public import SymPlGH.Even.Direct.OwnStartsRoute

/-!
# One typing start per strand at the route

Lemmas 14.34 and 14.37: every strand of the expansion (Lemma 14.23) has a chosen start, at an end or at a cut of a
circle, with a variable `x_τ`; of several starts of one strand one is chosen.

The typing starts of a vertex of the respelled terminal state of the route are its own starts, then its reads of the
labels no node starts (`routeTypingLabels_vertex`). The reads of all vertices carry distinct labels: each reads the
representative start of its strand (`startPieces_readLabels_nodup`), and every start piece is read at one port, so at
one vertex. An own start carries a label some node starts, a kept read one no node starts. So the typing starts of all
vertices carry distinct labels when their own starts do (`routeTypingLabels_nodup_of_own`), which they do
(`CutGraph.routeOwnStarts_nodup`); so the typing starts of the compiled state carry distinct labels
(`routeTypingMarks_labels_nodup`); they start no strand at a turn slot
(`routeTypingMarks_turns`), lie in the compiled expression (`routeTypingMarks_marksOK`), and the reading of the typing
starts reads every typing start at every tuple (`routeStartPrem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Lists

variable {α β γ δ : Type}

/-- The first components of a zip are a sublist of the first list. -/
theorem map_fst_zip_sublist : ∀ (l₁ : List α) (l₂ : List β), ((l₁.zip l₂).map Prod.fst).Sublist l₁
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, _ :: l₂ => by
      simp only [List.zip_cons_cons, List.map_cons]
      exact (map_fst_zip_sublist l₁ l₂).cons_cons a

/-- **Selections by pairwise exclusive tests of a list with distinct images have distinct images, all together.** -/
theorem nodup_flatMap_filter_map (l : List α) (f : α → γ) (Vs : List δ) (P : δ → α → Bool)
    (hf : (l.map f).Nodup) (hP : Vs.Pairwise fun v w => ∀ a ∈ l, P v a = true → P w a = true → False) :
    (Vs.flatMap fun v => (l.filter (P v)).map f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun v _ => ((List.filter_sublist).map f).nodup hf, hP.imp fun {v w} h => ?_⟩
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, hab⟩ := List.mem_map.mp hy
  obtain ⟨hal, hav⟩ := List.mem_filter.mp ha
  obtain ⟨hbl, hbw⟩ := List.mem_filter.mp hb
  obtain rfl := List.inj_on_of_nodup_map hf hbl hal hab
  exact h b hbl hav hbw

/-- The first components of a list indexed from `k`, selected by a test on them, are the selection of the list. -/
theorem filter_map_zipIdx (l : List α) (F : α → γ) (G : α × ℕ → β) (keep : γ → Bool) :
    ∀ k : ℕ, (((l.zipIdx k).map fun si => (F si.1, G si)).filter fun m => keep m.1).map Prod.fst =
      (l.filter (keep ∘ F)).map F := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih =>
      intro k
      rw [List.zipIdx_cons, List.map_cons, List.filter_cons, List.filter_cons]
      by_cases h : keep (F a) = true
      · simp only [Function.comp_apply, h, ↓reduceIte, List.map_cons, ih]
      · simp only [Function.comp_apply, h, Bool.false_eq_true, ↓reduceIte, ih]

end Lists

/-- **The representative starts carry distinct labels** (Lemma 14.34: one representative start for each strand), when
the strands are distinct. -/
theorem labelStarts_labels_nodup (p : MacroState) (h : p.strands.Nodup) :
    ((labelStarts p).map fun s => (positionLabel p s).getD (0, 0)).Nodup := by
  unfold labelStarts
  rw [List.map_filterMap]
  refine List.Nodup.filterMap (fun a a' b hb hb' => ?_) h
  have key : ∀ l, b ∈ ((drawingStarts p).find? fun s => decide (positionLabel p s = some l)).map
      (fun s => (positionLabel p s).getD (0, 0)) → b = l := by
    intro l hl
    obtain ⟨s, hs, rfl⟩ := Option.mem_map.mp hl
    have := List.find?_some hs
    simp only [decide_eq_true_eq] at this
    simp [this]
  exact (key a hb).symm.trans (key a' hb')

/-- **The start pieces read distinct labels** (Lemma 14.34): each reads its representative start. -/
theorem startPieces_readLabels_nodup (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
    (p : MacroState) (h : p.strands.Nodup) : ((startPieces progOf addrOf p).map (readLabel p)).Nodup := by
  have e : (startPieces progOf addrOf p).map (readLabel p) =
      ((startPieces progOf addrOf p).map Prod.fst).map fun s => (positionLabel p s).getD (0, 0) := by
    rw [List.map_map]
    rfl
  rw [e]
  exact ((map_fst_zip_sublist _ _).map _).nodup (labelStarts_labels_nodup p h)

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
/-- **The labels of the typing starts of a vertex of the respelled terminal state of the route**: those of its own
starts, then those of its reads of the labels no node starts, each read labelled by its representative start. -/
theorem routeTypingLabels_vertex {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) :
    marksLabels (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
        (respellState p) v) =
      (nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v).map Prod.fst ++
        ((((startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)).filter fun st =>
          decide (readPort (readEnd ((routeDeco X p).prog (respellState p))) st ∈ v.2)).filter fun st =>
            !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p)
              (readLabel (respellState p) st))).map (readLabel (respellState p))) := by
  have hown := routeOwnStarts_below X hT hprobes typed hlabels hLC hshp hv
  have h1 := typingMarks_eq_own_reads (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
    (fun lab => !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab)) (respellState p) v
    hown
  have h2 := CutGraph.decoTypingNodeMarks_turns (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
    (respellState p) v
  unfold marksLabels
  rw [h2, List.map_nil, List.append_nil]
  unfold decoTypingNodeMarks
  rw [h1, List.map_append]
  congr 1
  have hz := readsMarks_eq_zipIdx ((routeDeco X p).prog (respellState p))
    (readEnd ((routeDeco X p).prog (respellState p))) v.2
    (nodeReadsBaseF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (respellState p) v) 0
    (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
  rw [Nat.add_zero] at hz
  have hlab : ∀ st ∈ (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)).filter
      (fun st => decide (readPort (readEnd ((routeDeco X p).prog (respellState p))) st ∈ v.2)),
      pieceLabel ((routeDeco X p).prog (respellState p)) st = readLabel (respellState p) st :=
    fun st hst => (readLabel_route (X := X) p v st hst).1
  rw [hz]
  refine (filter_map_zipIdx ((startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)).filter
    (fun st => decide (readPort (readEnd ((routeDeco X p).prog (respellState p))) st ∈ v.2)))
    (pieceLabel ((routeDeco X p).prog (respellState p)))
    (fun si => nodeReadsBaseF (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (respellState p) v + si.2)
    (fun lab => !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab)) 0).trans ?_
  rw [List.map_congr_left fun st hst => hlab st (List.mem_of_mem_filter hst)]
  congr 1
  exact List.filter_congr fun st hst => by simp only [Function.comp_apply, hlab st hst]

open Classical in
/-- **The typing starts of the vertices of the respelled terminal state of the route carry distinct labels, all
together** (Lemma 14.34: one chosen start per strand), when their own starts do: the reads of all vertices read
distinct representative starts at distinct ports, and an own start carries a label some node starts, a kept read
one no node starts. -/
theorem routeTypingLabels_nodup_of_own {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p)
    (hO : ((respellState p).1.2.2.flatMap fun v => (nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf
      (respellState p) v).map Prod.fst).Nodup) :
    ((respellState p).1.2.2.flatMap fun v => marksLabels (decoTypingNodeMarks (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) (respellState p) v)).Nodup := by
  rw [List.flatMap_congr fun v hv => routeTypingLabels_vertex X hT hprobes typed hlabels hLC hshp hv]
  refine (perm_flatMap_append _ _ _).nodup_iff.mpr (List.nodup_append.mpr ⟨hO, ?_, ?_⟩)
  · simp only [List.filter_filter]
    have hB0 := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
    refine nodup_flatMap_filter_map _ _ _ _ (startPieces_readLabels_nodup _ _ (respellState p) hT.history.nodup)
      ((List.nodup_flatMap.mp hB0.ports).2.imp fun {v w} hvw st _ h1 h2 => ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    exact hvw h1.2 h2.2
  · intro a ha b hb hab
    obtain ⟨v, hv, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, -, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hb
    have hns := (List.mem_filter.mp hst).2
    have hstart := (routeNodeStarted_iff_startMarks X hT hprobes typed hlabels hLC m.1).mpr ⟨v, hv, m, hm, rfl⟩
    rw [hab] at hstart
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hns
    exact hns hstart

/-- **The typing starts of the route start no strand at a turn slot** (Lemma 14.34). -/
theorem routeTypingMarks_turns (p : MacroState) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    (routeTypingMarks X p nodePorts nodeTurns nodeCarried).2 = [] :=
  finalM_turnMarks (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts nodeTurns nodeCarried
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)
    fun v _ => CutGraph.decoTypingNodeMarks_turns (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p) (respellState p) v

/-- **The typing starts of the route carry distinct labels** (Lemma 14.34: one chosen start per strand), when the own
starts of its vertices do. -/
theorem routeTypingMarks_labels_nodup {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p)
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    (marksLabels (routeTypingMarks X p nodePorts nodeTurns nodeCarried)).Nodup :=
  nodup_marksLabels_finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts nodeTurns nodeCarried
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)
    (routeTypingLabels_nodup_of_own X hT hprobes typed hlabels hLC hshp
      (CutGraph.routeOwnStarts_nodup X hT hprobes typed hlabels hLC hshp))

/-- **The labels of the typing starts of the route at its variables are distinct.** -/
theorem routeTypingMarks_fst_nodup {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p)
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    ((routeTypingMarks X p nodePorts nodeTurns nodeCarried).1.map Prod.fst).Nodup :=
  (List.nodup_append.mp (routeTypingMarks_labels_nodup X hT hprobes typed hlabels hLC hshp nodePorts nodeTurns
    nodeCarried)).1

/-- **The reading of the typing starts of the route reads every typing start at its slot** (Lemma 14.34), at
every tuple of variables, every turn tuple, expression and word program. -/
theorem routeStartPrem {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p)
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (ws ws' : WordProgram)
    (letterCup letterCup' : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (c c' : CExpr (routeRd X).signature) {d : ℕ}
    (y t t' : List (Fin d)) (decoVal : ℕ → (routeRd X).Perms) :
    StartPrem (routeEx X) ws letterCup
      (startsReading (routeEx X) ws' letterCup' hpos (routeTypingMarks X p nodePorts nodeTurns nodeCarried) c' y t'
        decoVal) (routeTypingMarks X p nodePorts nodeTurns nodeCarried) c y t :=
  startPrem_startsReading_nodup (routeEx X) ws ws' letterCup letterCup' hpos
    (routeTypingMarks_turns X p nodePorts nodeTurns nodeCarried)
    (routeTypingMarks_labels_nodup X hT hprobes typed hlabels hLC hshp nodePorts nodeTurns nodeCarried) c c' y t t'
    decoVal

end Route

end SymPlGH.Record.Direct
