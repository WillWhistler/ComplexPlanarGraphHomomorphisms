module

public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Route.RouteCutRails
public import SymPlGH.Even.Direct.Route.RouteEnvRoute
public import SymPlGH.Even.Direct.CompactPhiW

/-!
# The letter fit at the expression of an entry of the route

See Lemma 14.37 (at the access to the word program the compressed program writes the recipe words of the
decorated replay).

The letters read by the word nodes of an expression do not change when its ports move to ports of a second program
carrying the same words (`lettersAt_mapAddr`), and they are read by a second table whose values read the same letters
(`lettersAt_of_letters`). So the oracle values of an instrumented elimination carrying the letters read by its word
nodes give the letter fit at the expression with its ports moved, over any table reading at every key the letters of
the value of the elimination (`wordNodesFit_letterFit_moved`).

At the route the compiled expression of the decorated replay carries its letters (`lettersW_decoFinalW_route`), and the
address map of the compressed program moves its ports to ports carrying their words (`routePhiOfW_ports`,
`portsMoved_compressDeco_compactProg`). So the expression of an entry, the compiled expression with its ports moved, has
the letter fit over every table reading at every key the letters of the value of the elimination
(`routeWalk_letterFit`): the premise `hfit` of the lifts of the strip values and the letter fit behind the kinds of the
turn slots of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The letters read at an expression with its ports moved -/

section Moved

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature} {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **The letters read by the word nodes of an expression are read by its word nodes with the ports moved** to ports
of a second program carrying the same words. -/
theorem lettersAt_mapAddr {G : Type} (P : DecoProgram) (O : ℕ → DecoSel R G) :
    ∀ (c : CExpr R.signature) (off : ℕ), c.PortsMoved ws ws' f → LettersReadAt X ws P O c off →
      LettersReadAt X ws' P O (c.mapAddr f) off
  | .comp g h, off, hc, hl => by
      refine ⟨lettersAt_mapAddr P O g off hc.1 hl.1, ?_⟩
      rw [nWord_mapAddr]
      exact lettersAt_mapAddr P O h _ hc.2 hl.2
  | .tensor g h, off, hc, hl => by
      refine ⟨lettersAt_mapAddr P O g off hc.1 hl.1, ?_⟩
      rw [nWord_mapAddr]
      exact lettersAt_mapAddr P O h _ hc.2 hl.2
  | .table l s t, _, hc, hl => fun E ps hE => hl E ps ((expandVars_mapAddr X (.table l s t) hc).symm.trans hE)
  | .identity q, _, hc, hl => fun E ps hE => hl E ps ((expandVars_mapAddr X (.identity q) hc).symm.trans hE)
  | .cup q, _, hc, hl => fun E ps hE => hl E ps ((expandVars_mapAddr X (.cup q) hc).symm.trans hE)
  | .cap q, _, hc, hl => fun E ps hE => hl E ps ((expandVars_mapAddr X (.cap q) hc).symm.trans hE)
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

/-- **The letters read by the word nodes of an expression are read by a second table over a second program** whose
values read at every key the letters of the values of the first. -/
theorem lettersAt_of_letters {G G' : Type} {P P' : DecoProgram} {O : ℕ → DecoSel R G} {O' : ℕ → DecoSel R G'}
    (h : ∀ k, decoSelLetters X.letterOf P' (O' k) = decoSelLetters X.letterOf P (O k)) (c : CExpr R.signature)
    (off : ℕ) (hl : LettersReadAt X ws P O c off) : LettersReadAt X ws P' O' c off :=
  shapesAt_mono (fun _ k hJ E ps hE => (h k).trans (hJ E ps hE)) c off hl

variable {RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R.letters H)
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **The letter fit at an expression with its ports moved** (Lemma 14.37): when the oracle
values of an instrumented elimination carry the letters read by its word nodes, the ports of its expression move to
ports of a second program carrying the same words, and a table over a third program reads at every key the letters of
the value of the elimination, every word node of the expression with its ports moved has, at its turn coordinates
over the second program, the readers of the letters of its value in the table. -/
theorem wordNodesFit_letterFit_moved (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) {P₀ P : DecoProgram} {W : NodeW R}
    {Tm : List (ℕ × DecoSel R ℕ)} (hW : LettersW X ws P₀ W) (hc : W.1.PortsMoved ws ws' f)
    (hTm : ∀ k, decoSelLetters X.letterOf P ((Tm.lookup k).getD (.lit [])) = decoSelLetters X.letterOf P₀ (valueW W k))
    (ρ : H) :
    WordNodesFit T X ws' (fun _ J off => NodeLetterFit X ws' (turnCoords X letterCup ws') Tm P J off) ρ
      (W.1.mapAddr f) 0 :=
  wordNodesFit_of_lettersAt T hcupX hcup_r Tm _ ρ 0
    (lettersAt_mapAddr P _ W.1 0 hc (lettersAt_of_letters hTm W.1 0 hW))

end Moved

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- **The letter fit at the expression of an entry of the route** (Lemma 14.37): at the
respelled terminal state, under the hypotheses of `routeDeco_laws`, at a straight-line program `S` of the keys of the
recipe words, the compiled expression of the decorated replay with its ports moved by the address map of the compressed
program `Pc` has, at every word node, the readers of the letters of its value at its turn coordinates over the
compressed program followed by the standalone nodes of any positions with sharing `Sh`, for every table `Tm` reading at
every key the letters of the value of the instrumented elimination. -/
theorem routeWalk_letterFit {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) (Tm : List (ℕ × DecoSel (routeRd X) ℕ))
    (hTm : ∀ k, decoSelLetters (routeEx X).letterOf
        (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
        ((Tm.lookup k).getD (.lit [])) =
      decoSelLetters (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
        (valueW (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)) k))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (ρ : H) :
    WordNodesFit Tl (routeEx X)
      (eraseDecorated (compactProg Sh
        (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))
      (fun _ J off => NodeLetterFit (routeEx X)
        (eraseDecorated (compactProg Sh
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg Sh
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))))
        Tm (compactProg Sh
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)) J off) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)).1
        (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) 0 := by
  have hW := lettersW_decoFinalW_route X hT hprobes typed hlabels hLC hpos
    (CutGraph.capsRead_route X hT hprobes
      ((routeDatumAt X (routeTyping X)).datum_laws (routeDatum_rangeSection X (routeTyping X))
        (routeLetters X).conj_emb) _)
  have hc := portsMoved_compressDeco_compactProg (fun _ => routeRecipeDatum X p) (respellState p) Sh
    (fun a ha => routePhiOfW_ports X hT hprobes typed hlabels hLC hS a ha) _
    (addrsIn_decoFinalW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p) (routeEx X) TT
      hpos TLab CO (routeRail X) (routeTableSide_listOneNode X))
  exact wordNodesFit_letterFit_moved Tl (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) hW hc hTm ρ

end Route

end SymPlGH.Record.Direct
