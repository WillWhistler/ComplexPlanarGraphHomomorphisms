module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripFitSorts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripFarWord
public import SymPlGH.Even.Direct.Route.RouteFamData

/-!
# The strip keys at the root of the walk of an input of the route

See Lemmas 14.36 and 14.37 (at a word subdivision), with the keys of the typed tables (Lemma 14.37).

At the root of the expression of the walk of an input, at the final state of its replay with the straight-line
program of the keys of the state, every strip table other than the transports lists in the merged table of the walk
one node read forward and then as its dual, a node of the program passing the sort condition of the keys
(`routeFam_fit_sorts`, `routeStripKey_fit_sorts`), and the node listed there reads the far word of every target port of
the strip shape (`routeFam_fit_far`, `routeStripKey_fit_farWord`).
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


variable {Ctx : Type} {bits : BitEncoding Ctx} (p : Ctx → MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
  (TP : Ctx → TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))) (ss : Ctx → List CEnd)
  (rd : Ctx → ℕ → ℕ → List (ℕ × ℕ)) (S : Ctx → KeySLP)

/-- **At the root of the walk of an input every strip table other than the transports lists a node of the program
passing the sort condition** (Lemmas 14.36 and 14.37, at a word subdivision), in the merged table of the walk, at the
straight-line program of the keys of the state. -/
theorem routeFam_fit_sorts (st : Ctx → MacroState) (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
    (hE : ∀ x, CExpr.expandVars 𝔛 (EvenDatumCore.routeWordsC (routeCutsOf X) (st x))
      ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
        (st x)) = some (⟨[], [], e₀ x⟩, ps x))
    (mk : Ctx → StartMarks) (PP : Program Ctx DecoProgram bits decoProgramBits) (x : Ctx)
    (hT : TerminalState (routeTable X (routeTyping X)) (p x)) (hprobes : ∀ q ∈ (p x).probes, q.Within (p x).1.1.length)
    (typed : (p x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (p x))
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (p x))
    (hcaps : PureCapsAt (routeRail X) (p x)) (hcups : CupsOffAt (routeRail X) (p x))
    (hss : StartsList (routeTableSide X).NT (routeDeco X (p x)) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (respellState (p x)) (ss x))
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X (p x)) (respellState (p x)) (rd x))
    (hstp : st x = respellState (p x))
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hmkp : (mk x).1 = (routeTypingMarks X (p x) (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).1)
    (hcutsEq : routeCutsOf X (respellState (p x)) = (routeRecipeDatum X (p x)).cuts)
    (hL : (p x).LeafHistory (routeTable X (routeTyping X)).oldLetters)
    (hfind : ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X (p x)).prog (respellState (p x)) →
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1)
    (hSk : S x = routeKeyWord X (p x)) (hPP : PP.run x = routeProgR X (p x) hpos (TP x) (ss x) (rd x))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (Xc : CompressedExpansion (routeRd X).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true →
      l ≠ (routeTable X (routeTyping X)).transportLabel →
      ∃ n, ((routeFamMerged X p hpos TP ss rd S x).1.lookup off).getD (.lit []) =
        .cat (.ref n 0 true) (.ref n 0 false) ∧
        (n < (PP.run x).length ∧ TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) n))
      ρ (routeFamCf X p hpos S x) 0 := by
  unfold routeFamMerged routeFamCf
  rw [hSk]
  exact routeStripKey_fit_sorts X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC
    hcaps hcups hpos letterCup hmkp hcutsEq hL hfind (TP x) hss hrd hPP
    (routeOriginTable X (p x) hpos) rfl Tl Xc ws ρ

/-- **At the root of the walk of an input the node listed at a strip table reads the far word of every target port of
the strip shape** (Lemmas 14.34 and 14.37), in the merged table of the walk. -/
theorem routeFam_fit_far (PP : Program Ctx DecoProgram bits decoProgramBits) (x : Ctx)
    (hT : TerminalState (routeTable X (routeTyping X)) (p x)) (hprobes : ∀ q ∈ (p x).probes, q.Within (p x).1.1.length)
    (typed : (p x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (p x))
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (p x))
    (hcaps : PureCapsAt (routeRail X) (p x)) (hcups : CupsOffAt (routeRail X) (p x))
    (hss : StartsList (routeTableSide X).NT (routeDeco X (p x)) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (respellState (p x)) (ss x))
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X (p x)) (respellState (p x)) (rd x))
    (hS : KeySLPOK (respellState (p x)) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState (p x))) (S x))
    (hPPf : PP.run x = routeFamPf X p hpos TP ss rd S x)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (Xc : CompressedExpansion (routeRd X).signature) (ρ : H) :
    WordNodesFit Tl Xc (eraseDecorated (routeFamPf X p hpos TP ss rd S x)) (fun _ J off => ∀ l a b,
      J = .table l a b → routeStripL X l = true → ∀ n,
      ((routeFamMerged X p hpos TP ss rd S x).1.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∀ A Y, portWordAt (eraseDecorated (routeFamPf X p hpos TP ss rd S x)) b =
          Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) →
        (((PP.run x).word n).map Prod.fst).map (routeEx X).letterOf = Y.map (routeEx X).letterOf)
      ρ (routeFamCf X p hpos S x) 0 := by
  rw [hPPf]
  exact routeStripKey_fit_farWord X hT hprobes typed hlabels hLC hcaps hcups hpos hS
    (TP x) hss hrd Tl Xc _ ρ

end Route

end SymPlGH.Record.Direct
