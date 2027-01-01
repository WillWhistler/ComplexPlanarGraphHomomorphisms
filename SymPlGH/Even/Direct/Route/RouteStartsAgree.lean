module

public import SymPlGH.Even.Direct.DecoStartCongr
public import SymPlGH.Even.Direct.Route.RouteTypingNodup
public import SymPlGH.Even.Direct.FinalStartMarksEnv
public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.MarksTrack
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteLetterSorts

/-!
# The reading of the typing starts of the route and the reading of its start marks agree on the program

Lemmas 14.34, 14.36 and 14.37.

The typing starts of the compiled state of the decorated replay of the route do not read the data of the nodes
(`routeTypingMarks_fst_famMarks`). The reading of the typing starts (`startsReading`, the slot of a start taken modulo
the readers of a letter) reads every typing start at its slot at every tuple (`routeStartPrem`), and starts dual letters
alike (`startsReading_dual_route`). On a tuple whose labels decode at the kinds of the variables, it starts every
letter of the decorated program at its label at the slot of the reading of the start marks of the walk
(`marksReading`, the slot `0` where the code does not decode): the start variable of the label reads a letter of the
sort of the label, which is the sort of the letter (`routeStarts_agree`). So the two readings give the typed oracle of
the route one turn tuple (`oracleTurns_tdReading_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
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

/-- **The typing starts of the route do not read the data of the nodes**: they are the start marks of the walk
(`finalM_marks_finalKt`). -/
theorem routeTypingMarks_fst_famMarks (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1 = routeFamMarks X p := by
  have hturn : ∀ v ∈ (respellState p).1.2.2,
      (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) (respellState p) v).2 =
        [] := fun v _ => CutGraph.decoTypingNodeMarks_turns _ _ _ _ v
  exact (CutGraph.finalM_marks_finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
    hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    nodePorts nodeTurns nodeCarried
    (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)
    hturn).trans
    (CutGraph.finalM_marks_finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
      hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])
      (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)
      hturn).symm

/-- **The reading of the starts of the route starts dual letters alike**: a letter and its dual have one sort. -/
theorem startsReading_dual_route (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (mk : StartMarks) (c : CExpr (routeRd X).signature) {d : ℕ}
    (y t : List (Fin d)) (decoVal : ℕ → (routeRd X).Perms) (lab : ℕ × ℕ) (x : Letter) :
    ((startsReading (routeEx X) ws letterCup hpos mk c y t decoVal).start lab
        ((routeDatumAt X (routeTyping X)).lo (dualLetter x))).val =
      ((startsReading (routeEx X) ws letterCup hpos mk c y t decoVal).start lab
        ((routeDatumAt X (routeTyping X)).lo x)).val := by
  have hs := (routeDatumAt X (routeTyping X)).routeExpansion_letterSort_dual (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table x
  have hrc : (routeRd X).readerCount ((routeDatumAt X (routeTyping X)).lo (dualLetter x)) =
      (routeRd X).readerCount ((routeDatumAt X (routeTyping X)).lo x) := by
    show (routeRd X).slots ((routeRd X).letterSort _) = (routeRd X).slots ((routeRd X).letterSort _)
    exact congrArg (routeRd X).slots hs
  show marksSlot (routeEx X) ws letterCup mk c y t lab % (routeRd X).readerCount _ =
    marksSlot (routeEx X) ws letterCup mk c y t lab % (routeRd X).readerCount _
  rw [hrc]

/-- **The reading of the typing starts and the reading of the start marks of the walk start every letter of the
decorated program alike** (Section 12), at a tuple whose labels decode at the kinds of the variables of
the compiled expression: the start variable of a label reads a letter of the sort of the label
(`routeTypingMarks_kinds`), which is the sort of every letter of the label (`LabelSorts`), so its code is a slot of
the readers of the letter (`startsReading_start_marksReading`). -/
theorem routeStarts_agree {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (routeRd X) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    {G : Type} {d : ℕ} (code : G ↪ Fin d) (y : List (Fin d))
    (hydec : ∀ (j : ℕ) (k : Option (Fin (routeRd X).letters)) (t : Fin d),
      (CExpr.varKinds (routeDecoExpr X p))[j]? = some k → y[j]? = some t →
        LabelDecodesL (routeRd X).readerCount code k t)
    (decoVal : ℕ → (routeRd X).Perms) :
    ∀ i, ∀ u ∈ ((routeDeco X p).prog (respellState p)).word i,
      ((startsReading (routeEx X) ws letterCup hpos (routeTypingMarks X p nodePorts nodeTurns nodeCarried)
          (routeDecoExpr X p) y [] decoVal).start u.2.1 ((routeEx X).letterOf u.1)).val =
        ((marksReading (routeEx X).letterOf (routeFamSlot0 X hpos) (routeFamMarks X p) y (routeFamVals X)).start
          u.2.1 ((routeEx X).letterOf u.1)).val := by
  intro i u hu
  obtain ⟨hk, hMK⟩ := routeTypingMarks_kinds X hT hprobes typed hlabels hLC hpos letterCup nodePorts nodeTurns
    nodeCarried
  have hsorts := (routeDeco_laws X hT hprobes typed hlabels hLC).sorts i u hu
  have hlt : ∀ s, (routeTypingMarks X p nodePorts nodeTurns nodeCarried).1.find? (fun s => s.1 == u.2.1) = some s →
      ∀ t, y[s.2]? = some t → (t : ℕ) < (routeRd X).readerCount ((routeEx X).letterOf u.1) := by
    intro s hs t ht
    have hmem := List.mem_of_find?_eq_some hs
    have hlab : s.1 = u.2.1 := by simpa using List.find?_some hs
    obtain ⟨a, ha⟩ := hk s hmem
    have hta : (t : ℕ) < (routeRd X).readerCount a := hydec s.2 (some a) t ha ht
    have e : (routeRd X).letterSort a = (routeRd X).letterSort ((routeEx X).letterOf u.1) := by
      rw [hMK s hmem a ha, hlab]
      exact hsorts.symm
    show (t : ℕ) < (routeRd X).slots ((routeRd X).letterSort _)
    rw [← e]
    exact hta
  rw [startsReading_start_marksReading (routeEx X) ws letterCup hpos (routeFamSlot0 X hpos) (routeFamSlot0_val X hpos)
    (routeTypingMarks_turns X p nodePorts nodeTurns nodeCarried) (routeDecoExpr X p) y decoVal (routeFamVals X) u.2.1
    _ hlt, routeTypingMarks_fst_famMarks X p hpos nodePorts nodeTurns nodeCarried]

end Route

end SymPlGH.Record.Direct
