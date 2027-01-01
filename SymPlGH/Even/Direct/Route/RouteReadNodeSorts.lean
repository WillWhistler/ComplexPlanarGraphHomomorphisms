module

public import SymPlGH.Even.Direct.Route.RouteWordMarks
public import SymPlGH.Even.Direct.Route.RouteNodeSortsP
public import SymPlGH.Even.Direct.Route.RouteRunNodeNames
public import SymPlGH.Even.Direct.CompactPrefixLetters
public import SymPlGH.Even.Direct.CompactLetterNodes
public import SymPlGH.Even.Direct.Route.RouteBaseRefs
public import SymPlGH.Even.Direct.Route.RouteMergedBuild
public import SymPlGH.Even.Direct.Route.RoutePcLength
public import SymPlGH.Even.Direct.TabNodeSortsReads

/-!
# The nodes read by the merged oracle of the route pass the sort condition of the keys

Lemmas 14.36 and 14.37, with the keys of the typed tables (Lemma 14.37: a key is kept only when its sort action
sends the start sorts to the prescribed global reader sorts).

The merged oracle of the route reads the nodes of the compressed program and, placed after it, the nodes of the slices
of the runs in their orientations and the nodes below them (`ReadNode`). Every letter of a node of the compressed
program and of a node of the slice of a run carries the name and the label of a letter node of the decorated replay
(`named_word_compactProg_prefix`, `routeRunNode_named`), so these nodes pass the sort condition of the keys
(`routeProgR_tabNodeSorts_run`); the condition passes to the nodes below (`tabNodeSorts_of_below`), so every node read
by the merged oracle passes it (`routeProgR_tabNodeSorts_readNode`). Hence the oracle of the base of a walk of the route
at the split merged table reads only the empty node and typed copies of nodes passing the condition
(`refsIn_routeBaseOr_sorts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Below

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (P : DecoProgram)

/-- **The sort condition passes to the nodes below a node** (Lemma 14.34): along the children, as parts of
concatenations, under duals and under decorations. -/
theorem tabNodeSorts_of_below {r j : ℕ} (hb : Below P r j) (h : TabNodeSorts T lo st P r) :
    TabNodeSorts T lo st P j := by
  induction hb with
  | refl => exact h
  | tail _ hc ih => exact tabNodeSorts_of_reads T lo st P hc.1 hc.2 ih

end Below

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Frames

section Route

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

variable {Ctx : Type} {bits : BitEncoding Ctx} (st : Ctx → MacroState)

set_option hygiene false in
/-- The word program of the state of a context. -/
local notation "𝔴" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

set_option hygiene false in
/-- The compressed expression of the state of a context. -/
local notation "𝔠" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)

variable (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))
  (mk : Ctx → StartMarks) (PP : Program Ctx DecoProgram bits decoProgramBits) (x : Ctx)

set_option hygiene false in
/-- The start readers of the labels at the route. -/
local notation "𝔯" => routeWordLabelStarts X st mk PP

include hE in
/-- **The nodes of the compressed program and the nodes of the slices of the runs, in either orientation, pass the
sort condition of the keys of the word tables at the route** (Lemma 14.37): their letters carry the names and labels
of letter nodes of the decorated replay, so each letter and its dual read as many slots as the sort of the start
reader of its label. -/
theorem routeProgR_tabNodeSorts_run {p : MacroState} (hstp : st x = respellState p)
    (hT : TerminalState (routeTable X (routeTyping X)) p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hmkp : (mk x).1 = (routeTypingMarks X p (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).1)
    (hcutsEq : routeCutsOf X (respellState p) = (routeRecipeDatum X p).cuts)
    (hL : p.LeafHistory (routeTable X (routeTyping X)).oldLetters)
    (hfind : ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X p).prog (respellState p) →
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (hPP : PP.run x = routeProgR X p hpos TP ss rd) {i : ℕ}
    (hi : i < (routePc X p).length ∨ ∃ (s n : ℕ) (rev dual : Bool) (g : AccTerm),
      ReadSeg.run s n rev dual g ∈ (routeCutReads X p hpos TP ss rd).segs ∧
        i = runNode ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).1
          ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).2.1 rev dual + (routePc X p).length) :
    TabNodeSorts 𝔗 (𝔛).letterOf (𝔯 x) (PP.run x) i := by
  have hw : ∀ d ∈ (PP.run x).word i,
      ∃ o, DecoNode.letter ((d.1.1, o), d.2.1) ∈ (routeDeco X p).prog (respellState p) := by
    rw [hPP]
    rcases hi with hi | ⟨_, _, _, _, _, hg, rfl⟩
    · exact named_word_compactProg_prefix _ _ _ (fun t ht => routeCompactDecoW_letterNamed X hT hprobes typed hlabels
        hLC (routeKeyWord_ok X hT hprobes typed hlabels) ht) hi
    · exact routeRunNode_named X hT hprobes typed hlabels hLC hpos TP hss hrd hg
  have h := routeSorts_of_readers X (PP.run x) (𝔯 x) (i := i)
    (routeTabNodeSorts_of_named X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup hmkp hcutsEq hL
      hfind hw)
  exact h

include hE in
/-- **Every node read by the merged oracle of the route passes the sort condition of the keys of the word tables**
(Lemma 14.37): the nodes of the compressed program and of the slices of the runs pass it
(`routeProgR_tabNodeSorts_run`), and so do the nodes below them (`tabNodeSorts_of_below`). -/
theorem routeProgR_tabNodeSorts_readNode {p : MacroState} (hstp : st x = respellState p)
    (hT : TerminalState (routeTable X (routeTyping X)) p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hmkp : (mk x).1 = (routeTypingMarks X p (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).1)
    (hcutsEq : routeCutsOf X (respellState p) = (routeRecipeDatum X p).cuts)
    (hL : p.LeafHistory (routeTable X (routeTyping X)).oldLetters)
    (hfind : ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X p).prog (respellState p) →
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (hPP : PP.run x = routeProgR X p hpos TP ss rd) {j : ℕ}
    (hj : ReadNode (routeCutReads X p hpos TP ss rd) (routePc X p) j) :
    TabNodeSorts 𝔗 (𝔛).letterOf (𝔯 x) (PP.run x) j := by
  rcases hj with hj | ⟨r, hle, ⟨s, n, rev, dual, g, hg, hr⟩, hb⟩
  · exact routeProgR_tabNodeSorts_run X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup hmkp
      hcutsEq hL hfind TP hss hrd hPP (Or.inl hj)
  · have hr' : r = runNode ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).1
        ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).2.1 rev dual + (routePc X p).length := by
      omega
    have hrs := routeProgR_tabNodeSorts_run X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup
      hmkp hcutsEq hL hfind TP hss hrd hPP (Or.inr ⟨s, n, rev, dual, g, hg, hr'⟩)
    rw [hPP] at hrs ⊢
    exact tabNodeSorts_of_below 𝔗 (𝔛).letterOf (𝔯 x) _ hb hrs

include hE in
/-- **The node `0` of the program of the merged oracle of the route passes the sort condition of the keys**: it is a
node of the compressed program, which is nonempty (`routePc_pos`). -/
theorem routeProgR_tabNodeSorts_zero {p : MacroState} (hstp : st x = respellState p)
    (hT : TerminalState (routeTable X (routeTyping X)) p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hmkp : (mk x).1 = (routeTypingMarks X p (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).1)
    (hcutsEq : routeCutsOf X (respellState p) = (routeRecipeDatum X p).cuts)
    (hL : p.LeafHistory (routeTable X (routeTyping X)).oldLetters)
    (hfind : ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X p).prog (respellState p) →
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (hPP : PP.run x = routeProgR X p hpos TP ss rd) :
    TabNodeSorts 𝔗 (𝔛).letterOf (𝔯 x) (PP.run x) 0 :=
  routeProgR_tabNodeSorts_run X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup hmkp hcutsEq hL
    hfind TP hss hrd hPP (Or.inl (routePc_pos X p))

include hE in
/-- **The oracle of the base of a walk of the route at the split merged table reads only the empty node and typed
copies of nodes passing the sort condition of the keys** (Lemma 14.37; the premise
`hOr` of the nodes read by the terms of the word nodes at the sort condition), when the stretches of the rail keys lie
in the program: it reads typed copies of nodes read by the merged oracle (`refsIn_routeBaseOr_merged`), which pass the
condition (`routeProgR_tabNodeSorts_readNode`). -/
theorem refsIn_routeBaseOr_sorts {p : MacroState} (hstp : st x = respellState p)
    (hT : TerminalState (routeTable X (routeTyping X)) p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hmkp : (mk x).1 = (routeTypingMarks X p (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).1)
    (hcutsEq : routeCutsOf X (respellState p) = (routeRecipeDatum X p).cuts)
    (hL : p.LeafHistory (routeTable X (routeTyping X)).oldLetters)
    (hfind : ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X p).prog (respellState p) →
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (hPP : PP.run x = routeProgR X p hpos TP ss rd) (tab : List (ℕ × ℕ))
    (origs : List (ℕ × List (KeyPiece (routeRd X))))
    (hw : ∀ off, (((moveOrigins tab origs).lookup off).getD []).any
        (pieceHasRail (routeProgR X p hpos TP ss rd) (routeRail X)) = true → ∀ w b s e p',
          (.inr (w, b, s, e, p') : KeyPiece (routeRd X)) ∈ ((moveOrigins tab origs).lookup off).getD [] →
            w < (routePc X p).length)
    (len : ℕ → ℕ) (kinds : List ℕ) (c : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (Wo : List GroupWordNode)
    (leafFlag : ℕ → Bool) (Y : List (Fin (textLabelCount (routeTDatum X)))) (off : ℕ) :
    RefsIn (fun j => j = 0 ∨ TypedNodeIn (Equiv.Perm (ClassVariant D DL DR C))
        (TabNodeSorts 𝔗 (𝔛).letterOf (𝔯 x) (PP.run x)) j)
      (routeBaseOr X (routeProgR X p hpos TP ss rd) c
        (normTurns len kinds (routeMerged (routeBuild X p hpos TP ss rd) (routePc X p) tab (routeRail X)
          (routeBuild X p hpos TP ss rd).turns origs).1) Wo leafFlag Y off) :=
  refsIn_typedNodeIn_imp
    (fun j hj => routeProgR_tabNodeSorts_readNode X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup
      hmkp hcutsEq hL hfind TP hss hrd hPP hj)
    (refsIn_routeBaseOr_merged X (routeCutReads X p hpos TP ss rd) (routePc X p) tab origs hw len kinds c Wo leafFlag Y
      off)

end Route

end SymPlGH.Record.Direct
