module

public import SymPlGH.Even.Direct.TurnStartFacts
public import SymPlGH.Even.Direct.Route.RouteMarksKinds
public import SymPlGH.Even.Direct.TypingMarksNode
public import SymPlGH.Even.Direct.TypingMarksRails
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.LabelsCoveredRoute
public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.Route.RouteNodeLetters
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The starts of the reference slots of the typed oracle of the route

Lemmas 14.34 and 14.37 (every strand of the expansion of Lemma 14.23 has one chosen start, at an end or at a cut of a
circle, with a variable `x_τ`, a position of the code of its reader) and Lemma 14.36 (the rails are summed letters, and
their labels carry no start), read at the typed datum (Lemma 14.24).

At the respelled state of a terminal state of the route, in the decorated replay of the route, the starts that type the
vertices (`decoTypingNodeMarks`) are among their starts, which are reader variables of their expressions reading letters
of the sorts of their labels; the elimination keeps both, so every typing start of the compiled expression is a reader
variable reading a letter of the sort of its label (`routeTypingMarks_kinds`). Take the values of a table over a
program `Pc` whose letters carry the names of their labels (`TurnLettersNamed`): every letter read by a value has the
name of the first letter node of its label in `Pc` and of a letter node of the program with its label. Then every
letter read has the sort of its label (`labelSort_of_letterNames`), and every reference datum is the typed copy of
such a letter (`turnLettersNamed_data`). Hence the start of every reference slot of the typed oracle whose label is
carried in `Pc` by a letter off the rails (`routeRefOff`) is read at its start variable by the start reader of its
label, at every tuple of the domain of the entry and the reading of the starts at the typing starts (`routeStartFacts`,
the hypothesis `hstart` of `turnsAtValuesK_route`), when the label of every such reference datum is the label of a
typing start (`TurnLabelsStarted`). A label carried in `Pc` by a letter on the rails carries no typing start
(`routeRail_unmarked`),
so the reading of the starts reads it at the slot `0`, and its reference slot is at a fixed position: the image of the
slot `0` of the default letter under the value of the product of its member and its decorations (`routeRailSlots`;
at the oracle of `turnsAtValuesK_route`, `routeRailSlots_route`). The owners of the respelled state have the facts of
their starts (`routeOwnerStarts_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The sorts of the letters of the compact program -/

section Sorts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A letter carrying the name of another is that letter or its dual.** -/
theorem eq_or_eq_dual_of_name {a : Letter} (o : Bool) :
    ((a.1, o) : Letter) = a ∨ ((a.1, o) : Letter) = dualLetter a := by
  obtain ⟨n, b⟩ := a
  cases o <;> cases b <;> simp [dualLetter]

/-- **A decorated letter with the name of a letter node of a labelled program with its label has the sort of its
label** (Lemma 14.34), when every letter of the labelled program does and a letter and its dual have one sort:
the letter is the letter of the node or its dual. -/
theorem labelSort_of_letterNames (X : CompressedExpansion R.signature) (P₀ : DecoProgram) (hLS : LabelSorts X P₀)
    (hsd : ∀ a : Letter, R.letterSort (X.letterOf (dualLetter a)) = R.letterSort (X.letterOf a)) {u : DecoLetter}
    (h : ∃ o, DecoNode.letter ((u.1.1, o), u.2.1) ∈ P₀) :
    R.letterSort (X.letterOf u.1) = labelSort X P₀ u.2.1 := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨i, hword⟩ := exists_word_of_letter_mem ho
  have hs := hLS i ((u.1.1, o), u.2.1, []) (by rw [hword]; exact List.mem_singleton_self _)
  rcases eq_or_eq_dual_of_name (a := u.1) o with h | h
  · rw [← h]
    exact hs
  · rw [← hsd, ← h]
    exact hs

/-- **The letters read by the values of a table carry the names of their labels** (Lemmas 14.34, 14.36 and 14.37): every
decorated letter read by the value of a key of `turns` over a program `Pc` has the name of the first letter node of
its label in `Pc` (`labelNodeLetter`), and the labelled program `P₀` has a letter node of that name with that label. -/
def TurnLettersNamed (Pc P₀ : DecoProgram) (turns : List (ℕ × DecoSel R ℕ)) : Prop :=
  ∀ off, ∀ x ∈ expandM Pc ((turns.lookup off).getD (.lit [])), (labelNodeLetter Pc x.1.2.1).1 = x.1.1.1 ∧
    ∃ o, DecoNode.letter ((x.1.1.1, o), x.1.2.1) ∈ P₀

/-- **Every reference datum of the turn slots of a table whose letters carry the names of their labels is the typed
copy of such a letter**, with its label: the letter of the datum is read by the value of some key
(`exists_key_expandM_of_inl_mem_turnDataL`). -/
theorem turnLettersNamed_data {RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
    (T : LiftedLetters RT R.letters H) (lo : Letter → Fin R.letters) (tl : Letter → H → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R.readerCount a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {turns : List (ℕ × DecoSel R ℕ)}
    {lifts : List (List H)} {Pc P₀ : DecoProgram} (c : CExpr R.signature) (h : TurnLettersNamed Pc P₀ turns) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL T lo tl hreaders₀ turns lifts Pc c 0)[m]? = some (Sum.inl dl) →
      ∃ u : DecoLetter, dl.2.2.1 = u.2.1 ∧ (∃ l : H, dl.2.1 = tl u.1 l) ∧ (labelNodeLetter Pc u.2.1).1 = u.1.1 ∧
        ∃ o, DecoNode.letter ((u.1.1, o), u.2.1) ∈ P₀ := by
  intro m dl hdm
  obtain ⟨off, x, hx, hxl, l, hl⟩ := exists_key_expandM_of_inl_mem_turnDataL T lo tl hreaders₀ hdual turns lifts Pc c 0
    dl (List.mem_of_getElem? hdm)
  obtain ⟨hn, ho⟩ := h off x hx
  exact ⟨x.1, hxl.symm, ⟨l, hl⟩, hn, ho⟩

end Sorts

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

/-- **The typing starts of the compiled respelled state of the route are reader variables, reading letters of the
sorts of their labels** (Lemma 14.34): at the respelled state of a terminal state of the route, in the
decorated replay of the route, the typing starts of every vertex are among its starts (`typingMarks_sublist`), which
are reader variables of the vertex with its reads, of letters of the sorts of their labels (`routeNodeMarks_kinds`), and
start no strand at a turn slot; the elimination keeps both (`marksIn_finalM`, `kinds_finalM`). -/
theorem routeTypingMarks_kinds {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    (∀ s ∈ (finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
        (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts nodeTurns nodeCarried
        (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
        (respellState p)).2.1,
      ∃ a, (CExpr.varKinds (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)))[s.2]? = some (some a)) ∧
    MarksKinds (labelSort (routeEx X) ((routeDeco X p).prog (respellState p)))
      (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
        (respellState p))
      (finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
        (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts nodeTurns nodeCarried
        (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
        (respellState p)).2 := by
  set Dd := routeDeco X p with hDd
  set p' := respellState p with hp'
  have hnode := routeNodeMarks_kinds X hT hprobes typed hlabels hLC hpos
  have hsub : ∀ v, (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd p' v).1.Sublist
      (nodeMarksOfF (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt
        Dd.segsAt Dd.memOf p' v).1 := fun v => typingMarks_sublist _ _ _
  have hturn : ∀ v, (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd p' v).2 = [] :=
    fun v => nodeMarksOfF_turns (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf
      Dd.cutsAt Dd.segsAt Dd.memOf p' v
  have hread : ∀ v ∈ p'.1.2.2, ∀ s ∈ (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd
      p' v).1, ∃ a, (CExpr.varKinds (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
        Dd.progOf Dd.addrOf Dd.raOf (decoCapOf (routeTableSide X).NT Dd) p' v))[s.2]? = some (some a) :=
    fun v hv s hs => (hnode v hv).1 s ((hsub v).subset hs)
  refine ⟨marksIn_finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
    Dd.raOf (decoCapOf (routeTableSide X).NT Dd) Dd.segsOf Dd.entOf nodePorts nodeTurns nodeCarried
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd) p' hread, ?_⟩
  have e1 : (finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf
      (decoCapOf (routeTableSide X).NT Dd) Dd.segsOf Dd.entOf nodePorts nodeTurns nodeCarried
      (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd) p').1.1 =
      compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf
        (decoCapOf (routeTableSide X).NT Dd) p' :=
    (congrArg Prod.fst (finalM_fst _ _ _ _ _ _ _ _ _ _ _ _ _ p')).trans (finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ p')
  have starts : ∀ s ∈ labelStarts p', Dd.addrOf p' s.1 < (Dd.progOf p').length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) p' s.1
  have hk := kinds_finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
    Dd.raOf (decoCapOf (routeTableSide X).NT Dd) Dd.segsOf Dd.entOf nodePorts nodeTurns nodeCarried
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd)
    (labelSort (routeEx X) (Dd.prog p')) letterCup p' (portWordAt_empty Dd.progOf Dd.addrOf p' starts)
    (kindsIn_stateNodesM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf
      Dd.raOf (decoCapOf (routeTableSide X).NT Dd) nodePorts nodeTurns nodeCarried
      (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) Dd)
      (labelSort (routeEx X) (Dd.prog p')) letterCup p' fun v hv => ?_)
  · intro s hs a ha
    exact hk s hs a ((congrArg (fun c => (CExpr.varKinds c)[s.2]?) e1).trans ha)
  refine ⟨⟨fun s hs => ?_, fun s hs => ?_⟩, fun s hs a ha => (hnode v hv).2 s ((hsub v).subset hs) a ha⟩
  · obtain ⟨a, ha⟩ := hread v hv s hs
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp ha
    exact hlt
  · rw [hturn v] at hs
    exact absurd hs List.not_mem_nil

/-- **The words of the respelled state of the route** in the decorated replay. -/
abbrev routeDecoWords (p : MacroState) : WordProgram :=
  compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)

/-- **The compiled expression of the respelled state of the route** in the decorated replay. -/
abbrev routeDecoExpr (p : MacroState) : CExpr (routeRd X).signature :=
  compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)

/-- **The typing starts of the compiled respelled state of the route** (Lemma 14.34; one start of a
strand is chosen): the
elimination of its vertices with their typing starts (`decoTypingNodeMarks`). -/
abbrev routeTypingMarks (p : MacroState) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) : StartMarks :=
  (finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts nodeTurns nodeCarried
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)).2

/-- **The reference data of the route read by their starts** (Lemmas 14.36 and 14.37: the rails are summed letters, and
their
labels carry no start): those whose label is carried, in the program `Pc`, by a letter off the rails. -/
abbrev routeRefOff (Pc : DecoProgram) (dl : ℕ × DecoLetter) : Bool :=
  !routeRail X (labelNodeLetter Pc dl.2.2.1)

/-- **A label of the rails carries no typing start** (Lemmas 14.34, 14.36 and 14.37): a decorated
letter with the name of
the first letter node of its label in a program `Pc` (`labelNodeLetter`), on the rails, and with the name of a letter
node of the program of the decorated replay with its label, has the label of a letter node of the program on the
rails, which no typing start carries (`routeTypingMarks_offRails`). -/
theorem routeRail_unmarked {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hs : routeShapes X p) (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (Pc : DecoProgram)
    {u : DecoLetter} (hname : (labelNodeLetter Pc u.2.1).1 = u.1.1)
    (hnode : ∃ o, DecoNode.letter ((u.1.1, o), u.2.1) ∈ (routeDeco X p).prog (respellState p))
    (hrail : routeRail X (labelNodeLetter Pc u.2.1) = true) :
    (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1.find? (fun s => s.1 == u.2.1) = none := by
  obtain ⟨o, ho⟩ := hnode
  have hoff := routeTypingMarks_offRails hT hprobes typed hlabels hLC hs (routeEx X) (routeTable X (routeTyping X))
    nodePorts nodeTurns nodeCarried
  have hr : routeRail X ((u.1.1, o) : Letter) = true := by
    have e : routeRail X ((u.1.1, o) : Letter) = routeRail X (labelNodeLetter Pc u.2.1) := by
      simp only [routeRail, hname]
    rw [e]
    exact hrail
  rw [List.find?_eq_none]
  intro s hs' hsl
  rw [beq_iff_eq] at hsl
  exact hoff s hs' _ ho hr hsl

/-- **The owners of a respelled terminal state of the route have the facts of their starts** (Lemma 14.34):
from the facts of the live owners of the route (`ownerLiveFacts_route`), at the shapes of the owners of the route,
their read caps and the units at their read input segments, the tables of the owners giving no value and the
occurrence targets off the rails (`routeOccTarget_offRail`). -/
theorem routeOwnerStarts_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hcapR : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      RecipeCapsRead ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p)) (routeRail X)
        (routeEx X) letterCup r)
    (hTin : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → (routeRd X).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1) :
    RouteOwnerStarts X p := fun v hv r hr =>
  ⟨letterCup, _, _, (fun _ _ _ _ _ _ => none) v, _,
    (ownerLiveFacts_route X hT hprobes typed hlabels hLC hshapes letterCup (fun _ _ _ _ _ _ => none)
      (fun _ => rfl) hcapR (routeOccTarget_offRail X hT hprobes typed hlabels hshapes) hTin v hv r hr).start⟩

end Route

end SymPlGH.Record.Direct
