module

public import SymPlGH.Even.Direct.Route.RouteWordMarks
public import SymPlGH.Even.Direct.Route.RouteNodeSortsP
public import SymPlGH.Even.Direct.Route.RouteRunNodeNames
public import SymPlGH.Even.Direct.CompactPrefixLetters
public import SymPlGH.Even.Direct.CompactLetterNodes

/-!
# The sort nodes of the program of the merged oracle of the route

Lemmas 14.36 and 14.37, with the keys of the typed tables (Lemma 14.37: a key is kept only when its sort action
sends the start sorts to the prescribed global reader sorts).

The program of the merged oracle of the route is the compressed program followed by the standalone nodes of the
positions with sharing. Every letter of a node of the compressed program carries the name and the label of a letter
node of the decorated replay (`named_word_compactProg_prefix`, `routeCompactDecoW_letterNamed`), and so does every
letter of the node of the slice of a run (`routeRunEntry_named`, `routeRunNode_named`). A letter with the name and
label of a letter node of the decorated replay reads as many slots as the start reader of its label
(`routeTabNodeSorts_of_named`, `routeSorts_of_readers`), so these nodes pass the sort condition of the keys
(`routeProgR_tabNodeSorts`). A list of references reading only such nodes reads only nodes passing it
(`refs_sorts_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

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
/-- **The nodes of the compressed program and the nodes of the slices of the runs pass the sort condition of the keys
of the word tables at the route** (Lemma 14.37): their letters carry the names and labels of letter nodes of
the decorated replay, so each letter and its dual read as many slots as the sort of the start reader of its label. -/
theorem routeProgR_tabNodeSorts {p : MacroState} (hstp : st x = respellState p)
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
    (hi : i < (routePc X p).length ∨ ∃ (s n : ℕ) (g : AccTerm),
      ReadSeg.run s n false false g ∈ (routeCutReads X p hpos TP ss rd).segs ∧
        i = ((routeCutReads X p hpos TP ss rd).runEntry (s, n)).1 + (routePc X p).length) :
    ∀ d ∈ (PP.run x).word i,
      (𝔘).readerCount ((𝔛).letterOf d.1) = (routeTDatum X).slots ((routeTDatum X).letterSort
          ((𝔗).lo (𝔯 x d.2.1).1 (𝔯 x d.2.1).2)) ∧
        (𝔘).readerCount ((𝔛).letterOf (dualLetter d.1)) = (routeTDatum X).slots ((routeTDatum X).letterSort
          ((𝔗).lo (𝔯 x d.2.1).1 (𝔯 x d.2.1).2)) := by
  refine routeSorts_of_readers X (PP.run x) (𝔯 x) ?_
  refine routeTabNodeSorts_of_named X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup hmkp
    hcutsEq hL hfind ?_
  rw [hPP]
  rcases hi with hi | ⟨s, n, g, hg, rfl⟩
  · exact named_word_compactProg_prefix _ _ _ (fun t ht => routeCompactDecoW_letterNamed X hT hprobes typed hlabels
      hLC (routeKeyWord_ok X hT hprobes typed hlabels) ht) hi
  · exact routeRunEntry_named X hT hprobes typed hlabels hLC hpos TP hss hrd hg

end Route

end SymPlGH.Record.Direct
