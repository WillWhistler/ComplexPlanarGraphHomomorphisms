module

public import SymPlGH.Even.Direct.Route.RouteWordTabsWalk
public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.Route.RouteDecoShape
public import SymPlGH.Even.Direct.HendsFlags

/-!
# The start marks of the word tables of the route

Lemma 14.34, (Lemma 14.37).

The start marks read by the word tables of a context are those of an expression with the same expansion as the text of
the context. Two such expressions have the same kinds of variables (`varKinds_congr_expand`), so:

* `routeWordMarks_readers`: when every start of the marks is a reader variable of that expression, the first start of
  every label is a reader variable of the text (the premise of `routeWordStarts_combine`);
* `routeWordLabel_sorts`: when the starts read letters of the sorts of their labels and every letter node of the
  program has the sort of its label or carries a label of no start all of whose letter nodes have one name, the
  letters of the program read as many slots as the start readers of their labels (the premise of
  `routeWordLabel_readers`); the first letter node of a label comes no later than any other (`labelNodeLetter_le`).

At the route the marks are the typing starts of the compiled respelled state in the decorated replay, whose
expression has the expansion of the text with the readers at the cuts (`routeDeco_expandVars_cut`), and they are reader
variables of letters of the sorts of their labels (`routeTypingMarks_kinds`): `routeWordMarks_route`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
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

set_option hygiene false in
/-- The matrices of the coupons of the route. -/
local notation "𝔪" => routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "𝔥" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option hygiene false in
/-- The copy reorders of the route. -/
local notation "𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

set_option hygiene false in
/-- The laws of the typed datum of the route. -/
local notation "𝔩" => routeTD_laws X (routeTyping X)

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
  {ws' : WordProgram} {c' : CExpr (𝔘).signature} (h' : CExpr.expandVars 𝔛 ws' c' = some (⟨[], [], e₀ x⟩, ps x))

set_option hygiene false in
/-- The start readers of the labels at the route. -/
local notation "𝔯" => routeWordLabelStarts X st mk PP

include hE in
/-- **A letter of the name and label of a letter node of the decorated replay reads as many slots as the start reader
of its label** (Lemmas 14.24 and 14.34): at the route, over the compact program, the letter has the sort of its label
(`labelSort_of_letterNames`); a label of a start has its start reader of that sort (`routeTypingMarks_kinds`), a label
of no start its first letter node of the program, which carries the name of the letter (`hfind`; at the compact
program `routeFindSome_compactProg`).
-/
theorem routeWordLetter_sort_named {p : MacroState} (hstp : st x = respellState p)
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
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1) {y : Letter} {lab : ℕ × ℕ}
    (hy : ∃ o, DecoNode.letter ((y.1, o), lab) ∈ (routeDeco X p).prog (respellState p)) :
    (𝔘).readerCount ((𝔛).letterOf y) = (𝔘).readerCount (𝔯 x lab).2 := by
  have hx : CExpr.expandVars 𝔛 (EvenDatumCore.routeWordsC (routeCutsOf X) (respellState p))
      ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
        (respellState p)) = some (⟨[], [], e₀ x⟩, ps x) := by
    rw [← hstp]
    exact hE x
  have h₀ := (routeDeco_expandVars_cut X hT hprobes typed (routeCutsOf X) hcutsEq
    (hends_of_leafHistory hT hprobes hL)).trans hx
  obtain ⟨-, hkind⟩ := routeTypingMarks_kinds X hT hprobes typed hlabels hLC hpos letterCup (fun _ _ => [])
    (fun _ _ => []) (fun _ _ => [])
  have hK : MarksKinds (labelSort 𝔛 ((routeDeco X p).prog (respellState p))) (routeDecoExpr X p) (mk x) := by
    unfold MarksKinds
    rw [hmkp]
    exact hkind
  have hsd := (routeDatumAt X (routeTyping X)).routeExpansion_letterSort_dual (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
  have hLS := (routeDeco_laws X hT hprobes typed hlabels hLC).sorts
  have hsort : (𝔘).letterSort ((𝔛).letterOf y) = labelSort 𝔛 ((routeDeco X p).prog (respellState p)) lab :=
    labelSort_of_letterNames 𝔛 _ hLS hsd (u := (y, lab, [])) hy
  have hstart : 𝔯 x lab = routeStart 𝔗 𝔛 (𝔴 x) (𝔠 x) (mk x) (labelDefault 𝔛 (PP.run x)) lab := rfl
  have hd : (𝔘).letterSort (labelDefault 𝔛 (PP.run x) lab) =
      labelSort 𝔛 ((routeDeco X p).prog (respellState p)) lab := by
    obtain ⟨o, ho⟩ := hy
    have hf := hfind ((y.1, o), lab) ho
    have hl : labelNodeLetter (PP.run x) lab = (y.1, false) := by
      unfold labelNodeLetter
      rw [hf]
      rfl
    show (𝔘).letterSort ((𝔛).letterOf (labelNodeLetter (PP.run x) lab)) = _
    rw [hl]
    have h1 := labelSort_of_letterNames 𝔛 _ hLS hsd (u := ((y.1, false), lab, [])) ⟨o, ho⟩
    exact h1
  have hst : (𝔘).letterSort (𝔯 x lab).2 = labelSort 𝔛 ((routeDeco X p).prog (respellState p)) lab := by
    rw [hstart]
    unfold routeStart
    split
    · rename_i s hf
      split
      · rename_i a π ho
        have hv : (CExpr.varKinds (𝔠 x))[s.2]? = some (some a) := by
          rw [← map_fst_liftOffsets 𝔗 𝔛 (𝔴 x) (𝔠 x), List.getElem?_map, ho]
          rfl
        rw [← varKinds_congr_expand 𝔛 h₀ (hE x)] at hv
        have h1 := hK s (List.mem_of_find?_eq_some hf) a hv
        have hl : s.1 = lab := by simpa using List.find?_some hf
        rw [hl] at h1
        exact h1
      · exact hd
    · exact hd
  show (𝔘).slots ((𝔘).letterSort _) = (𝔘).slots ((𝔘).letterSort _)
  rw [hsort, hst]

include hE in
/-- **The letters of a node whose letters carry the names and labels of letter nodes of the decorated replay read as
many slots as the start readers of their labels**, with their duals (the condition `TabNodeSorts` of the keys of the
word tables at the route; `routeWordLetter_sort_named`). -/
theorem routeTabNodeSorts_of_named {p : MacroState} (hstp : st x = respellState p)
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
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1) {i : ℕ}
    (hw : ∀ d ∈ (PP.run x).word i, ∃ o, DecoNode.letter ((d.1.1, o), d.2.1) ∈ (routeDeco X p).prog (respellState p)) :
    ∀ d ∈ (PP.run x).word i, (𝔘).readerCount ((𝔛).letterOf d.1) = (𝔘).readerCount (𝔯 x d.2.1).2 ∧
      (𝔘).readerCount ((𝔛).letterOf (dualLetter d.1)) = (𝔘).readerCount (𝔯 x d.2.1).2 := by
  intro d hd
  have hsd := (routeDatumAt X (routeTyping X)).routeExpansion_letterSort_dual (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
  have h := routeWordLetter_sort_named X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup hmkp
    hcutsEq hL hfind (hw d hd)
  refine ⟨h, ?_⟩
  rw [← h]
  show (𝔘).slots ((𝔘).letterSort _) = (𝔘).slots ((𝔘).letterSort _)
  rw [hsd]

end Route

end SymPlGH.Record.Direct
