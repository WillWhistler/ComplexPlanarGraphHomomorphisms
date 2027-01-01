module

public import SymPlGH.Even.Direct.Route.RouteProgRSorts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeysOne
public import SymPlGH.Even.Direct.Core.CoreStripNodes

/-!
# The node of the strip value of an island strip of the route passes the sort condition

See Lemmas 14.36 and 14.37, with the keys of the typed tables (Lemma 14.37).

At every strip table met by the walk of the expression of the entry of the route, other than the transports, the merged
table lists one node read forward and then as its dual, the entry of the run of the strip placed after the compressed
program (`routeStripKey_fit_zero_lt`); that node is a node of the program and passes the sort condition of the keys
(`routeProgR_tabNodeSorts`): `routeStripKey_fit_sorts`, read at every reached word subdivision by
`coreReached_stripNode`.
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
/-- **At every strip table met by the walk of the expression of the entry of the route, other than the transports, the
merged table lists one node read forward and then as its dual, a node of the program passing the sort condition of the
keys of the word tables** (Lemmas 14.36 and 14.37). -/
theorem routeStripKey_fit_sorts {p : MacroState} (hstp : st x = respellState p)
    (hT : TerminalState (routeTable X (routeTyping X)) p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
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
    (hPP : PP.run x = routeProgR X p hpos TP ss rd)
    (origs : List (ℕ × List (KeyPiece (routeRd X))))
    (horig : origs = (finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p) t.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (Xc : CompressedExpansion (routeRd X).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true →
      l ≠ (routeTable X (routeTyping X)).transportLabel →
      ∃ n, ((routeMerged (routeBuild X p hpos TP ss rd) (routePc X p) (routeTab X p) (routeRail X)
          (routeBuild X p hpos TP ss rd).turns origs).1.lookup off).getD (.lit []) =
        .cat (.ref n 0 true) (.ref n 0 false) ∧
        (n < (PP.run x).length ∧ ∀ d ∈ (PP.run x).word n,
          (𝔘).readerCount ((𝔛).letterOf d.1) = (routeTDatum X).slots ((routeTDatum X).letterSort
              ((𝔗).lo (𝔯 x d.2.1).1 (𝔯 x d.2.1).2)) ∧
            (𝔘).readerCount ((𝔛).letterOf (dualLetter d.1)) = (routeTDatum X).slots ((routeTDatum X).letterSort
              ((𝔗).lo (𝔯 x d.2.1).1 (𝔯 x d.2.1).2))))
      ρ (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).1 (routeTab X p)) 0 := by
  refine WordNodesFit.mono (fun _ J off h l a b hJ hsl htl => ?_) ρ _ 0
    (CutGraph.routeStripKey_fit_zero_lt X hT hprobes typed hlabels hLC hcaps hcups hpos
      (routeKeyWord_ok X hT hprobes typed hlabels) _ _ TP ss rd origs horig Tl Xc ws ρ)
  obtain ⟨n, hlk, hlt, s₀, len, hmem, hn⟩ := h l a b hJ hsl htl
  refine ⟨n, hlk, by rw [hPP]; exact hlt, ?_⟩
  exact routeProgR_tabNodeSorts X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup hmkp hcutsEq
    hL hfind TP hss hrd hPP (Or.inr ⟨s₀, len, .one, hmem, hn⟩)

end Route

end SymPlGH.Record.Direct
