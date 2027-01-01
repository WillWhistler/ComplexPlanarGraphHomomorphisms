module

public import SymPlGH.Even.Direct.Route.RouteFamTypedMerged
public import SymPlGH.Even.Direct.Cut.CutStartRouteAt
public import SymPlGH.Even.Direct.Cut.CutStartInner
public import SymPlGH.Even.Direct.Elim.ElimLiftRows
public import SymPlGH.Even.Direct.Route.RouteOwnerWrap
public import SymPlGH.Even.Direct.Route.RouteTypingNodup

/-!
# The starting ends of the walk of the route

Lemmas 14.34 and 14.35 (the physical rails have no starts of their own), Lemmas 14.34 and 14.37, at the
typed datum of Lemma 14.24.

The start readers of the compiled state of the decorated replay of the route read the sorts of the rail letters of the
replay at every lift: a label of a letter of the replay is found by the compressed program with the name the replay
finds there (`routeReplay_findSome`), so the default letters of the labels agree (`labelDefault_routeFam`), and no
typing start carries a rail label (`routeFam_hrailSt`). The runs of the coupon nodes and the starting ends of the owners
are typed at their start readers from the typing of the initial nodes of the elimination (`portsTypedL_routeNodes`,
`hcoup_route`, `hown_route`, `hanc_route`), every owner node being in order (`elimInv_routeOwners`); so the merged
values of the walk are typed without these hypotheses (`routeFam_typedMerged_starts`).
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

/-- **The decorated replay of the route finds, at the label of every letter node, the name of that letter node**: its
letter nodes of one label carry one name (`routeReplay_name_eq`). -/
theorem routeReplay_findSome {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {t : Letter × (ℕ × ℕ)} (ht : DecoNode.letter t ∈ (routeDeco X p).prog (respellState p)) :
    ((routeDeco X p).prog (respellState p)).findSome? (nodeLetterAt t.2) = some t.1.1 := by
  cases hf : ((routeDeco X p).prog (respellState p)).findSome? (nodeLetterAt t.2) with
  | none =>
      have h0 := List.findSome?_eq_none_iff.mp hf (DecoNode.letter t) ht
      simp [nodeLetterAt] at h0
  | some n =>
      obtain ⟨y, hy, hfy⟩ := List.exists_of_findSome?_eq_some hf
      have hyn : ∃ u : Letter × (ℕ × ℕ), y = DecoNode.letter u ∧ u.2 = t.2 ∧ u.1.1 = n := by
        cases y <;> simp [nodeLetterAt] at hfy
        exact ⟨_, rfl, hfy.1, hfy.2⟩
      obtain ⟨u, rfl, hul, hun⟩ := hyn
      rw [← hun]
      exact congrArg some (routeReplay_name_eq X hT hprobes typed hlabels hLC hy ht hul).symm

/-- **At a label of a letter read in the decorated replay of the route the default letters of the compressed program
of an entry and of the replay agree** (`routeFindSome_compactProg`, `routeReplay_findSome`). -/
theorem labelDefault_routeFam {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) {j : ℕ} {b : Bool} {u : DecoLetter}
    (hu : u ∈ decoWordAt ((routeDeco X p).prog (respellState p)) j b) :
    labelDefault (routeEx X) (compactProg Sh PCW[p, S]) u.2.1 =
      labelDefault (routeEx X) ((routeDeco X p).prog (respellState p)) u.2.1 := by
  obtain ⟨t, ht, -, hl⟩ := exists_letterNode_of_mem_decoWordAt hu
  unfold labelDefault labelNodeLetter
  rw [hl, routeFindSome_compactProg X hT hprobes typed hlabels hLC hS Sh t ht,
    routeReplay_findSome X hT hprobes typed hlabels hLC ht]

/-- **The start readers of the compiled state of the decorated replay of the route read the sorts of the rail letters
of the replay at every lift** (Lemmas 14.35 and 14.37; the hypothesis `hrailSt` of `inputPuts_terminal` at the route,
at the default letters of the compressed program of an entry): the default letters agree with those of the replay at
its labels (`labelDefault_routeFam`), and `hrailSt_routeStart` holds over the replay, no typing start carrying the
label
of a rail letter (`routeTypingMarks_offRails`). -/
theorem routeFam_hrailSt {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt ((DD[p]).prog (RP[p])) j b, routeRail X u.1 = true →
      ∀ m w : Equiv.Perm (ClassVariant D DL DR C), (routeTDatum X).letterSort ((TLr).lo w (routeStart TLr (routeEx X)
        (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
          (labelDefault (routeEx X) (compactProg Sh PCW[p, S])) u.2.1).2) =
        (routeTDatum X).letterSort ((TLr).lo m ((routeEx X).letterOf u.1)) := by
  intro j b u hu hr m w
  have hst : routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
        (labelDefault (routeEx X) (compactProg Sh PCW[p, S])) u.2.1 =
      routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
        (labelDefault (routeEx X) ((routeDeco X p).prog (respellState p))) u.2.1 := by
    unfold routeStart
    rw [labelDefault_routeFam X hT hprobes typed hlabels hLC hS Sh hu]
  rw [hst]
  refine hrailSt_routeStart TLr (routeEx X) (routeDecoWords X p) _ _ _ QR (routeRail X)
    (fun s hs j' b' u' hu' m' hq => ?_) (fun l l' hl hl' e => ?_)
    (fun m' x h v => routeLift_sorts X (routeTyping X) _ _ x (routeSummed_rail X (routeTyping X) _ _ m' x h) v m')
    (fun m' x h => routeRail_summed X (routeTyping X) _ _ (routePerm X) m' x h) j b u hu hr m w
  · obtain ⟨t, ht, h1, h2⟩ := exists_letterNode_of_mem_decoWordAt hu'
    rw [← routeFamMarks_decoFinal X p hpos] at hs
    have hru := routeSummed_rail X (routeTyping X) _ _ m' u'.1 hq
    have hn : t.1.1 = u'.1.1 := by rcases h1 with h | h <;> rw [h] <;> rfl
    rw [h2]
    exact routeTypingMarks_offRails hT hprobes typed hlabels hLC hshp (routeEx X) TT (fun _ _ => []) (fun _ _ => [])
      (fun _ _ => []) s hs t ht ((routeRail_of_name X hn).trans hru)
  · exact eq_or_dualLetter_of_name (routeReplay_name_eq X hT hprobes typed hlabels hLC hl hl' e)

/-- **The merged values of the walk of the route are typed** (`routeFam_typedMerged`), the starting ends of the
coupon nodes and of the owners typed at the start readers of the compiled state of the decorated replay
(`portsTypedL_routeNodes`, `hcoup_route`, `hown_route`, `hanc_route`, every owner node in order by
`elimInv_routeOwners`), and the start readers reading the sorts of the rail letters (`routeFam_hrailSt`). -/
theorem routeFam_typedMerged_starts {p : MacroState} (hT : TerminalState TT p)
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
    (hσ : ∀ j : Fin (routeRd X).letters, RouteCoupons.IsRail (κ := routeKeyData X (routeTyping X)) j → (TLr).σ j = 1)
    (hstrand : ∀ s b, (TLr).σ ((routeEx X).letterOf ((routeTable X (routeTyping X)).L.strand s, b)) = 1)
    (hcur : ∀ M, (routeTyping X).cur M → (TLr).σ ((routeEx X).letterOf (M, false)) = 1) :
    RouteTypedMerged TLr hτ (pairValue hτ.act hτ.mul (CRT[p, hpos, TP, ss, rd]).build.words
        (liftLeaf TLr code (EvenProg.outPC TLr (routeEx X) WSF[p, hpos, TP, ss, rd, S])
          (routeExpr WF[p, hpos] PHI[p, S]) y))
      (routeEx X) WSF[p, hpos, TP, ss, rd, S] (routeExpr WF[p, hpos] PHI[p, S]) (routeFamMarks X p, [])
      (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]
      (turnCoords (routeEx X) (routeLetterCup X) WSF[p, hpos, TP, ss, rd, S]) (routeRail X)
      (routeMovedOrigins X p hpos S) (routeMovedInputs X p hpos S) := by
  have hslots := routeDeco_slotsAt X hT hprobes TLr
  have hownE := elimInv_routeOwners X hT hprobes typed hlabels hLC hshp hcups hpos TLr
    (routeStart TLr (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2
      (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S])) (fun _ => 1) hmate (routeTL_dual X) hσ hstrand hcur
  have hlab := routeTypingMarks_fst_nodup X hT hprobes typed hlabels hLC hshp
    (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
    (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt TLab CO
        (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
    (nodeCarriedOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      ((routeDeco X p).resetFlags (routeTableSide X).NT))
  have hPT := portsTypedL_routeNodes X hT hprobes typed hlabels hLC hshp hpos TLr (routeTurnCoords X p) (fun _ => 1)
    (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) hmate (routeTL_dual X) hslots hlab hownE
  have hRA := readsAt_routeNodes X hT hprobes typed hlabels hLC hshp hpos TLr (routeTurnCoords X p) (fun _ => 1)
    (labelDefault (routeEx X) PF[p, hpos, TP, ss, rd, S]) hmate (routeTL_dual X) hslots hlab hownE
  exact routeFam_typedMerged X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd hτ hmate hdual hlo hsd
    code y hE hcompT hWT htab hP empty hout hsrc hShape hok hlenW (fun _ => 1)
    (routeFam_hrailSt X hT hprobes typed hlabels hLC hshp hpos hS _)
    (hcoup_route X hT hprobes typed hlabels hLC hpos hPT.1)
    (hown_route X hT hprobes typed hlabels hLC hpos hShape hPT.1
      (hanc_route X hT hprobes typed hlabels hLC hshp hpos (routeTL_dual X) hRA))

end Route

end SymPlGH.Record.Direct
