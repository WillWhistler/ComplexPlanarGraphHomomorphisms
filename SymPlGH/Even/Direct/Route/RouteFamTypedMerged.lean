module

public import SymPlGH.Even.Direct.Route.RouteFamInputs
public import SymPlGH.Even.Direct.Route.RouteFamLetters
public import SymPlGH.Even.Direct.Route.RouteRailSummed
public import SymPlGH.Even.Direct.LabelledRouteDataAt
public import SymPlGH.Even.Direct.Route.RouteMergedTyping
public import SymPlGH.Even.Direct.Route.RouteValueFollow
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Even.Direct.Route.RouteTypedLinks

/-!
# The merged values of the walk of the route are typed

Lemmas 14.34 and 14.37, at the typed datum of Lemma 14.24.

At the respelled terminal state of the route, with a straight-line program of the keys of the recipe words, a starts
list and read lists of the cut graph, the walk of the route reads the merged values over the compressed program with
the pieces, the origins and the inputs of the tracking elimination moved there by the address map. The merged values
are typed (`routeFam_typedMerged`, `routeTypedMerged_build` at the walk): over the lifted letters of the route, the
summed letters being the typed rails, at the keys without rails by the compact values, at the rail keys by the values
of the instrumented elimination over the decorated replay, and at the inputs by the solutions of the cut graph.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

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
local notation "CRT[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1

set_option quotPrecheck false in
local notation "PF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]

set_option quotPrecheck false in
local notation "WSF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  eraseDecorated (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])

set_option quotPrecheck false in
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option quotPrecheck false in
local notation "QR" => railTyped (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names (routeRail X)

set_option quotPrecheck false in
local notation "DD[" p "]" => routeDeco X p

set_option quotPrecheck false in
local notation "RP[" p "]" => respellState p

/-- **The merged values of the walk of the route are typed** (Lemmas 14.34 and 14.37; the
hypothesis `htm` of `routeFam_htyped` is its first part): `routeTypedMerged_build` at the walk of the route, over the
compressed program with the pieces (`routeFam_hreadRun`, `routeFam_hαN`, `routeFam_hLL`, `routeFam_hwT`,
`routeFam_hwI`), the summed letters being the typed rails (`routeSummed_rail`, `routeLift_sorts`, `routeRail_summed`),
the rail keys read against the values of the instrumented elimination over the decorated replay (`routeFam_hslotsT`,
`routeFam_hshortT`, `routeFam_hblkT`), the inputs typed by the solutions of the cut graph (`routeFam_hputI`), and the
genuine cups and caps of the letters of the expansion read off their coupons.

The values of the instrumented elimination read the read words of the word nodes and follow the lifts of their turn
coordinates (`routeLettersAt_valueW`, `routeSelLiftsFollow_valueW`, its tables `htab` with references of at most one
letter). Hypotheses: `hcompT`, the compact values at the keys without rails typed at the lifts of the turn coordinates
(the hypothesis of `hdatT_of_railFree`); `hWT`, the values of the instrumented elimination typed over the decorated
replay at the lifts of the turn coordinates; the hypotheses of `inputPuts_terminal` at the route; `hE`, the expansion
of the expression. -/
theorem routeFam_typedMerged {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (routeTDatum X).Reg (routeTDatum X).Reg (routeLetters X).K.K}
    {act : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {hreaders : ∀ l a, (routeTDatum X).readerCount ((TLr).lo l a) = (routeRd X).readerCount a}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((routeTDatum X).slots s))}
    (hτ : SlotTwist TLr A act (routeRd X).readerCount hreaders τ)
    {tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter} {loT : Letter → Fin (routeTDatum X).letters}
    (hmate : ∀ x, (TLr).σ ((routeEx X).letterOf (dualLetter x)) = ((TLr).σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((TLr).σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = (TLr).lo l ((routeEx X).letterOf x))
    (hsd : ∀ y, (routeTDatum X).letterSort (loT (dualLetter y)) = (routeTDatum X).letterSort (loT y))
    {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d) (y : List (Fin d))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) = some (E, ps))
    (hcompT : ∀ off < nWord (routeExpr WF[p, hpos] PHI[p, S]),
      (routeMovedOrigins X p hpos S off).any (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = false →
      TypedSelM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
          (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
            (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf PF[p, hpos, TP, ss, rd, S]
        (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
        ((((compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length).lookup off).getD (.lit [])).map
          (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
            (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
              (routeExpr WF[p, hpos] PHI[p, S]) y)))
        ((slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
          (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
          (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []))
    (hWT : ∀ off < nWord (routeExpr WF[p, hpos] PHI[p, S]),
      (routeMovedOrigins X p hpos S off).any (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = true →
      TypedSelM hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
          (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
            (routeExpr WF[p, hpos] PHI[p, S]) y)) (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
        (routeStart TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S])
          (routeFamMarks X p, []) (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]))
        ((((decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p)).2.2.1.lookup off).getD (.lit [])).map (AccTerm.eval (fun j =>
            (⟨(liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).1,
              (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
                (routeExpr WF[p, hpos] PHI[p, S]) y j).2⟩ :
              (routeTDatum X).Perms ⋊[actHom hτ.act hτ.mul] Equiv.Perm (ClassVariant D DL DR C))) fun _ => 1))
        ((slotLiftsC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]
          (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S])
          (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S]) 1
          (routeExpr WF[p, hpos] PHI[p, S])).getD off []))
    (htab : TabOK ((routeDeco X p).prog (respellState p))
      (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)))
    (hP : ((RP[p]).1.2.2.flatMap Prod.snd).Nodup)
    (empty : (routeDecoWords X p).word ((DD[p]).progOf (RP[p])).length = [])
    (hout : ∀ v < (RP[p]).1.2.2.length, OutOK (routeEx X) (routeDecoWords X p) ((DD[p]).addrOf (RP[p]))
      (vertexAt (RP[p]) v).2 (exprNodeW (routeRd X) (nodeExprReadsC (routeEx X) (routeTableSide X).NT TT
        (DD[p]).progOf (DD[p]).addrOf (DD[p]).raOf (decoCapOf (routeTableSide X).NT (DD[p])) (RP[p])
        (vertexAt (RP[p]) v))))
    (hsrc : ∀ v r, (vertexAt (RP[p]) v).1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = TLab →
      ∀ j < ((RP[p]).1.1.word c.2.1).length, routeRail X (Expr.letterOf (RP[p]).1.1 (c.2.1, j)) = false)
    (hShape : ∀ v < (RP[p]).1.2.2.length, ∀ r, (vertexAt (RP[p]) v).1 = .inr r →
      OwnerWalkShape TLr (routeEx X) ((DD[p]).words (RP[p])) (routeTableSide X).NT ((DD[p]).raOf (RP[p]))
        ((DD[p]).cutsAt (RP[p])) ((DD[p]).prog (RP[p])) ((DD[p]).segsAt (RP[p])) ((DD[p]).addrOf (RP[p]))
        ((DD[p]).segsAt (RP[p])) (RP[p]).1.1 LO TS (routeRail X) r (vertexAt (RP[p]) v).2)
    (hok : ∀ v < (RP[p]).1.2.2.length, KtExprOK (routeRd X) TLr (routeEx X) (routeDecoWords X p)
      ((DD[p]).addrOf (RP[p])) (vertexAt (RP[p]) v).2
        (vertexExpr (routeEx X) (routeTableSide X).NT TT (DD[p]) (RP[p]) v))
    (hlenW : ∀ v < (RP[p]).1.2.2.length, ∀ k < (vertexAt (RP[p]) v).2.length,
      (portWordAt (routeDecoWords X p) (portAt ((DD[p]).addrOf (RP[p])) (portOf (RP[p]) v k))).length =
        portLen (RP[p]) (portOf (RP[p]) v k))
    (tw : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    (hrailSt : ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt ((DD[p]).prog (RP[p])) j b, routeRail X u.1 = true →
      ∀ m w : Equiv.Perm (ClassVariant D DL DR C), (routeTDatum X).letterSort ((TLr).lo w (routeStart TLr (routeEx X)
        (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
          (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) u.2.1).2) =
        (routeTDatum X).letterSort ((TLr).lo m ((routeEx X).letterOf u.1)))
    (hcoup : ∀ v < (RP[p]).1.2.2.length, (∃ l, (vertexAt (RP[p]) v).1 = .inl l) →
      ∀ k < (vertexAt (RP[p]) v).2.length, ∀ i < portLen (RP[p]) (portOf (RP[p]) v k),
        CutStart (routeTableSide X).NT (DD[p]) (routeRail X) LO TS (RP[p]) (.term v k i) →
        SegTyped TLr (routeEx X).letterOf (routeStart TLr (routeEx X) (routeDecoWords X p)
            (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
              (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S])) tw ((DD[p]).prog (RP[p]))
          (portSegsW ((DD[p]).segsOf (RP[p])) (portOf (RP[p]) v k))
          (vertexPortLift (routeEx X) (routeTableSide X).NT TT (DD[p]) hpos TLab CO (routeRail X) (RP[p]) TLr
            (portOf (RP[p]) v k)) i 1)
    (hown : ∀ x b v r, ownerOf (RP[p]) x.1 = some (v, r) → x ∈ Expr.positions (RP[p]).1.1 r →
      routeRail X (endLetter (DD[p]) (RP[p]) (.own x b)).1 = false →
      CutStart (routeTableSide X).NT (DD[p]) (routeRail X) LO TS (RP[p]) (.own x b) →
        EndTyped TLr (routeEx X) ((DD[p]).words (RP[p])) (routeTableSide X).NT ((DD[p]).raOf (RP[p]))
          ((DD[p]).cutsAt (RP[p])) (routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
            (routeDecoFinal X hpos p).2 (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S])) tw
          ((DD[p]).prog (RP[p])) ((DD[p]).segsAt (RP[p])) r
          (vertexLift (routeEx X) (routeTableSide X).NT TT (DD[p]) hpos TLab CO (routeRail X) (RP[p]) TLr v) 1
          (x, b)) :
    RouteTypedMerged TLr hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
        (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
          (routeExpr WF[p, hpos] PHI[p, S]) y))
      (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) (routeFamMarks X p, [])
      (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]
      (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S]) (routeRail X)
      (routeMovedOrigins X p hpos S) (routeMovedInputs X p hpos S) := by
  have hreadRun := routeFam_hreadRun X hT hprobes typed hlabels hLC hpos hS TP hss hrd
  have hc : (routeDecoExpr X p).PortsMoved (routeDecoWords X p) WSF[p, hpos, TP, ss, rd, S]
      fun q => (phiOf PHI[p, S] q.1, q.2) := by
    rw [← decoFinalW_fst_route X p hpos]
    exact routeFinal_portsMoved X hT hprobes typed hlabels hLC hpos hS _
  exact routeTypedMerged_build hτ _ hpos (routeEx X) hmate hdual hlo hsd QR WSF[p, hpos, TP, ss, rd, S]
    (routeExpr WF[p, hpos] PHI[p, S]) (routeFamMarks X p, []) (CRT[p, hpos, TP, ss, rd]) PCW[p, S]
    ((routeDeco X p).prog (respellState p)) (routeRail X) (routeMovedOrigins X p hpos S)
    (routeMovedInputs X p hpos S) (routeLetterCup X) (routeLetterCap X) (routeRail X) (fun _ => rfl) (fun _ => rfl)
    (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) hE hreadRun
    (routeFam_hαN X hT hprobes typed hlabels hLC hshp hS) (fun x => routeRail_dual X x)
    (fun m x h => routeSummed_rail X (routeTyping X) _ _ m x h)
    (routeFam_hLL X hT hprobes typed hlabels hLC hS)
    (fun m x h v => routeLift_sorts X (routeTyping X) _ _ x (routeSummed_rail X (routeTyping X) _ _ m x h) v m)
    (fun m x h => routeRail_summed X (routeTyping X) _ _ (routePerm X) m x h)
    (fun off _ w b s e x h => routeFam_hwT X hT hprobes typed hlabels hLC hpos hS off w b s e x h)
    (fun off _ w b s e x h => routeFam_hwI X hT hprobes typed hlabels hLC hpos hS off w b s e x h)
    (hdatT_of_railFree hτ _ PF[p, hpos, TP, ss, rd, S] _ QR (routeRail X) _ _ _ _ hcompT)
    _ hWT
    (fun off _ hra => routeFam_hslotsT X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hτ _ off hra)
    (fun off hoff _ => routeSelLiftsFollow_valueW X hT hprobes typed hlabels hLC hpos hS _ _ htab hE TLr 1 off hoff)
    (routeLettersAt_valueW X hT hprobes typed hlabels hLC hpos hS _ _)
    (routeFam_hshortT X hT hprobes typed hlabels hLC hpos hS _ TLr WSF[p, hpos, TP, ss, rd, S] 1)
    (routeFam_hblkT X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd)
    (fun off _ => routeFam_hputI X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hc hτ hlo hmate hdual
      hsd (fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h) QR
      (fun m x h => routeRail_summed X (routeTyping X) _ _ (routePerm X) m x h)
      (fun m u y' h => routeLift_sorts X (routeTyping X) _ _ y' h u m) hP empty hout hsrc hShape hok hlenW tw _
      hrailSt hcoup hown code y off)

end Route

end SymPlGH.Record.Direct
