module

public import SymPlGH.Even.Direct.CompactFollow
public import SymPlGH.Even.Direct.Route.RouteValueFollow
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRuns
public import SymPlGH.Even.Direct.Cut.CutTableShapes
public import SymPlGH.Even.Direct.Route.RouteMergedRails

/-!
# The merged values of the keys without rails of the route follow the lifts

Lemmas 14.36 and 14.37, with Section 13.

A value with the slot data of a second value has its letters (`decoSelLetters_of_slotData_eq`). At a key of the route
whose pieces carry no rail the merged value is the compact value read off the cut graph, whose slots are those of the
value of the instrumented elimination; the compact values have the shapes of the table references whatever program
they follow (`tableRefShape_route`, `tableRefShape_rebase`), and the strip entries of the route read two runs
(`routeStrip_twoRuns`). So the merged value of every key without rails follows the lifts of the turn coordinates of its
word node in the expression of the entry (`routeMergedFollow_railFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

omit [Fintype H] in
/-- **A value with the slot data of a second value has its letters.** -/
theorem decoSelLetters_of_slotData_eq (lo : Letter → Fin R₀.letters) {Q P : DecoProgram}
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (h : CutGraph.slotDataM hτ pv Q σ = CutGraph.slotDataM hτ pv P σ') :
    decoSelLetters lo Q σ = decoSelLetters lo P σ' := by
  rw [← map_slotDatumLetter_slotDataM hτ pv lo Q σ, ← map_slotDatumLetter_slotDataM hτ pv lo P σ', h]

end Slots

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

set_option quotPrecheck false in
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
    (respellState p) TP ss rd).build

/-- **The merged value of every key without rails of the route follows the lifts of the turn coordinates of the
expression of the entry** (Section 13 and Lemmas 14.36 and 14.37): at the respelled terminal state, under the
hypotheses of `routeDeco_laws`, at the positions with sharing read off the cut graph placed after the compressed
program, when at every key without rails of the expression of the entry the merged value has the slot data of the
value of the instrumented elimination over the decorated program of the replay, its members read at any reading. -/
theorem routeMergedFollow_railFree {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    {Tl : LiftedLetters RT (routeRd X).letters H} {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
    {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist Tl A act (routeRd X).readerCount hreaders τ)
    (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (origT : ℕ → List (KeyPiece (routeRd X)))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (routeExpr (WF[p, hpos]).1 PHI[p, S]) = some (E, ps))
    (hslots : ∀ off < nWord (routeExpr (WF[p, hpos]).1 PHI[p, S]),
      (origT off).any (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false →
      CutGraph.slotDataM hτ pv (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
          (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) pv (routeRail X)
            (compactTurns CRB[p, hpos, TP, ss, rd] (PCW[p, S]).length) origT off) =
        CutGraph.slotDataM hτ pv ((routeDeco X p).prog (respellState p))
          ((((WF[p, hpos]).2.2.1.lookup off).getD (.lit [])).map ev)) :
    ∀ off < nWord (routeExpr (WF[p, hpos]).1 PHI[p, S]),
      (origT off).any (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false →
      SelLiftsFollow Tl (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
        (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) pv (routeRail X)
          (compactTurns CRB[p, hpos, TP, ss, rd] (PCW[p, S]).length) origT off)
        ((slotLiftsC Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
          (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
          (EvenProg.outPC Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))) 1
          (routeExpr (WF[p, hpos]).1 PHI[p, S])).getD off []) := by
  have hc := routeFinal_portsMoved X hT hprobes typed hlabels hLC hpos hS CRB[p, hpos, TP, ss, rd]
  have hE0 : CExpr.expandVars (routeEx X) ((routeDeco X p).words (respellState p)) (WF[p, hpos]).1 =
      some (E, ps) := by
    rw [← expandVars_mapAddr (routeEx X) _ hc]
    exact hE
  have hm : ∀ off, (origT off).any (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) =
      false → mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) pv (routeRail X)
        (compactTurns CRB[p, hpos, TP, ss, rd] (PCW[p, S]).length) origT off =
      (((compactTurns CRB[p, hpos, TP, ss, rd] (PCW[p, S]).length).lookup off).getD (.lit [])).map pv := by
    intro off hfree
    simp [mergedOracle, mergeKey, hfree]
  set good : ℕ → Prop := fun k => k < nWord (routeExpr (WF[p, hpos]).1 PHI[p, S]) ∧
    (origT k).any (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false with hgood
  have hl : ∀ k, good k → decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
      (((compactTurns CRB[p, hpos, TP, ss, rd] (PCW[p, S]).length).lookup k).getD (.lit [])) =
      decoSelLetters (routeEx X).letterOf ((routeDeco X p).prog (respellState p)) (valueW WF[p, hpos] k) := by
    intro k ⟨hk, hfree⟩
    have h := decoSelLetters_of_slotData_eq hτ pv (routeEx X).letterOf (hslots k hk hfree)
    rw [hm k hfree, decoSelLetters_map, decoSelLetters_map] at h
    exact h
  have hshape0 := tableRefShape_route X hT hprobes typed hlabels hLC hpos TP ss rd Tl (routeEx X)
    ((routeDeco X p).words (respellState p)) 1
  rw [← finalExpr_route X hT hprobes typed hlabels hLC hpos] at hshape0
  have hshape : WordNodesFit Tl (routeEx X) ((routeDeco X p).words (respellState p))
      (fun _ J o => good o → TableRefShape (compactTurns CRB[p, hpos, TP, ss, rd] (PCW[p, S]).length)
        (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeStripL X) J o) 1 (WF[p, hpos]).1 0 :=
    WordNodesFit.mono (fun _ J o h _ => tableRefShape_rebase _ _ _ _ J o h) 1 _ 0 hshape0
  intro off hoff hfree
  rw [hm off hfree, selLiftsFollow_map]
  exact selLiftsFollow_on_moved Tl (letterCap := routeLetterCap X) (rail := routeRail X) (fun _ => rfl) (fun _ => rfl)
    (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) (routeStripL X)
    (routeStrip_twoRuns X Tl _) _ good
    (lettersW_decoFinalW_route X hT hprobes typed hlabels hLC hpos
      (CutGraph.capsRead_route X hT hprobes
        ((routeDatumAt X (routeTyping X)).datum_laws (routeDatum_rangeSection X (routeTyping X))
          (routeLetters X).conj_emb) _))
    hl hshape hE0 hc off hoff ⟨hoff, hfree⟩

end Route

end SymPlGH.Record.Direct
