module

public import SymPlGH.Even.Direct.Elim.ElimValueFollow
public import SymPlGH.Even.Direct.DenRouteMoved

/-!
# The values of the elimination of the route at the expression of an entry

Lemmas 14.36 and 14.37, with Lemma 14.24.

At the respelled terminal state of the route, under the hypotheses of `routeDeco_laws`, the values of the instrumented
elimination of the decorated replay, their members read in any group, carry the letters read by the word nodes of the
expression of an entry, the compiled expression with its ports moved by the address map of the compressed program
(`routeLettersAt_valueW`): the premise `hfitW` of `routeTypedMerged_build`. When their values at the tables have
references of at most one letter they follow the lifts of the turn coordinates of the expression of the entry
(`routeSelLiftsFollow_valueW`): the premise `hfollowW`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns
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

set_option quotPrecheck false in
local notation "WF[" p ", " hpos "]" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

/-- **The compiled expression of the decorated replay of the route moves its ports to the expression of an entry**
(Lemma 14.34): at the respelled terminal state, under the hypotheses of `routeDeco_laws`, the address map of the
compressed program moves the ports of the final expression of the instrumented elimination to ports of the compressed
program followed by the standalone nodes of any positions with sharing carrying the same words. -/
alias routeFinal_portsMoved := SymPlGH.Record.Direct.routeWalk_portsMoved

/-- **The values of the elimination of the route carry the letters read by the word nodes of the expression of an
entry** (Lemma 14.37): at the respelled terminal state, under the hypotheses of
`routeDeco_laws`, at a straight-line program `S` of the keys of the recipe words and any positions with sharing `Sh`,
the values of the instrumented elimination of the decorated replay with their members read in any group, over the
decorated program of the replay, have at every word node of the expression of the entry the letters read by its
expansion over the compressed program. -/
theorem routeLettersAt_valueW {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) {G : Type} (g : AccTerm → G) :
    LettersReadAt (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S])) ((routeDeco X p).prog (respellState p))
      (fun off => (((WF[p, hpos]).2.2.1.lookup off).getD (.lit [])).map g)
      (routeExpr (WF[p, hpos]).1 PHI[p, S]) 0 :=
  lettersAt_valueW_moved g
    (lettersW_decoFinalW_route X hT hprobes typed hlabels hLC hpos
      (CutGraph.capsRead_route X hT hprobes
        ((routeDatumAt X (routeTyping X)).datum_laws (routeDatum_rangeSection X (routeTyping X))
          (routeLetters X).conj_emb) _))
    (routeFinal_portsMoved X hT hprobes typed hlabels hLC hpos hS Sh)

/-- **The values of the elimination of the route follow the lifts of the turn coordinates of the expression of an
entry** (Lemmas 14.24 and 14.37): at the respelled terminal state, under the hypotheses of `routeDeco_laws`, when
the values of the instrumented elimination of the decorated replay at its tables have references of at most one letter
and the expression of the entry has an expansion over the compressed program, every value with its members read in any
group follows, over the decorated program of the replay, the lifts of the turn coordinates of its word node in the
expression of the entry, read from any right lift. -/
theorem routeSelLiftsFollow_valueW {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) {G : Type} (g : AccTerm → G)
    (htab : TabOK ((routeDeco X p).prog (respellState p)) WF[p, hpos])
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S]))
      (routeExpr (WF[p, hpos]).1 PHI[p, S]) = some (E, ps))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (ρ : H) :
    ∀ off < nWord (routeExpr (WF[p, hpos]).1 PHI[p, S]),
      SelLiftsFollow Tl (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
        ((((WF[p, hpos]).2.2.1.lookup off).getD (.lit [])).map g)
        ((slotLiftsC Tl (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S]))
          (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg Sh PCW[p, S])))
          (EvenProg.outPC Tl (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S]))) ρ
          (routeExpr (WF[p, hpos]).1 PHI[p, S])).getD off []) := by
  have hc := routeFinal_portsMoved X hT hprobes typed hlabels hLC hpos hS Sh
  have hE0 : CExpr.expandVars (routeEx X) ((routeDeco X p).words (respellState p)) (WF[p, hpos]).1 = some (E, ps) := by
    rw [← expandVars_mapAddr (routeEx X) _ hc]
    exact hE
  exact selLiftsFollow_valueW_moved Tl (letterCap := routeLetterCap X) (rail := routeRail X) (fun _ => rfl)
    (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) g
    (lettersW_decoFinalW_route X hT hprobes typed hlabels hLC hpos
      (CutGraph.capsRead_route X hT hprobes
        ((routeDatumAt X (routeTyping X)).datum_laws (routeDatum_rangeSection X (routeTyping X))
          (routeLetters X).conj_emb) _))
    htab hE0 hc ρ

end Route

end SymPlGH.Record.Direct
