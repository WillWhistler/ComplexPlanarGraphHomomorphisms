module

public import SymPlGH.Even.Direct.Route.RouteLeafRefs
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLifts

/-!
# The strip condition at the walk of an entry of the route

Lemma 14.37, with the diagonal rule of Lemmas 14.35 and 14.36 in the case of a string passing a node, read at the lifts
of the letters (Lemma 14.24).

At the respelled state of a typed terminal state of the route with the shapes of the owners, the oracle of the walk of
an entry satisfies the strip condition at every word node (`routeStrips_stripPairW_route`): the condition `Qw` of the
oracle fit of the walk for the diagonal of the strip turns. Its premises are discharged at the route: the caps of the
owners are pure and their cups off the rails (the shapes of the owners), the starts list and the read lists of the cut
graph are given (`positionsRouteP_starts`, `positionsRouteP_reads`), the cups are off the rails
(`routeCupsOff_terminal`), the expression of the entry expands closed over the compressed
program, the lifted letters of the route have the permutation laws, and the lifts and the letters of the strip values
hold at the merged table (`routeStrips_pre` with `routeWalk_letterFit_route` and `routeWalk_nodeLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd).build
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "WF[" p ", " hpos "]" =>
  (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1
local notation "HRD" => fun l a => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The expression of an entry of the route expands closed over the compressed program** (Lemma 14.34):
its ports moved by the address map carry the words of the decorated replay (`expandVars_routeExpr_decoFinalW`), where
the compiled expression is closed (`routeDeco_compileC_closed`). -/
theorem routeEntry_closed_at {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    ∃ (e : OExpr (routeRd X).signature [] []) (ps : List ℕ),
      CExpr.expandVars (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S])) (routeExpr WF[p, hpos] PHI[p, S]) =
        some (⟨[], [], e⟩, ps) := by
  obtain ⟨e, ps, h⟩ := routeDeco_compileC_closed X hT hprobes typed hlabels hLC
  refine ⟨e, ps, ?_⟩
  have h1 := expandVars_routeExpr_decoFinalW (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
    (routeEx X) TT hpos TL CO (routeRail X) (routeTableSide_listOneNode X) Sh
    (Pc := PCW[p, S]) (tab := PHI[p, S]) (fun a ha => routePhiOfW_ports X hT hprobes typed hlabels hLC hS a ha)
  refine h1.trans ?_
  have h2 : WF[p, hpos] = compressReplayC (routeEx X) (routeTableSide X).NT TT
      (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).progOf
      (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).addrOf
      (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).raOf
      (decoCapOf (routeTableSide X).NT (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p))
      (respellState p) :=
    finalW_fst (routeEx X) (routeTableSide X).NT TT _ _ _ _ _ _ _ _ _ (respellState p)
  exact (congrArg (CExpr.expandVars (routeEx X) _) h2).trans h

/-- **The oracle of the walk of an entry of the route satisfies the strip condition at every word node**
(Lemma 14.37, with the diagonal rule of Lemmas 14.35 and 14.36 in the case of a string passing a node): at the
respelled state of a typed terminal state with its owner labels, label components, the shapes of the owners and cups
off the rails, at a straight-line program `S` of the keys of the recipe words, a starts list and read lists of the
cut graph, over the merged table of the entry and in a reading `D` whose dual letters keep the sorts and the starts of
their letters, every strip table reads one typed node forward and then as its genuine dual under one member, the two
readings filling the target around the source. `routeStrips_stripPairW` with its premises
discharged; the condition `Qw` of `rwOracleFits`
for `stripTurnsDiag_of_fits`. -/
theorem routeStrips_stripPairW_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hs : routeShapes X p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (hdual : ∀ x l, tl (dualLetter x) ((routeTL X).σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    {Dr : DecoReading (routeTDatum X)} (hD : DualStarts Dr) (val : ℕ → (routeTDatum X).Perms) :
    WordNodesFit (routeTL X) (routeEx X)
      (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off => StripPairW
        (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
        (routeStripL X) J
        (DecoSel.den (typedDecoProgram (routeTL X) (routeEx X).letterOf tl
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) Dr
          (tdOracleL (routeTL X) (routeEx X).letterOf HRD
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
            (tableOracle (normTurns (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len
              (wordKinds (routeStripL X) TL (routeExpr WF[p, hpos] PHI[p, S]))
              (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
                (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1) val)
            (slotLiftsC (routeTL X) (routeEx X)
              (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
              (turnCoords (routeEx X) (routeLetterCup X)
                (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
              (EvenProg.outPC (routeTL X) (routeEx X)
                (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
              1 (routeExpr WF[p, hpos] PHI[p, S])) off)))
      1 (routeExpr WF[p, hpos] PHI[p, S]) 0 := by
  have hcaps : PureCapsAt (routeRail X) p := hs.pure_caps
  obtain ⟨e₀, ps₀, hE₀⟩ := routeEntry_closed_at X hT hprobes typed hlabels hLC hpos hS
    CRB[p, hpos, TP, ss, rd]
  have hpre := routeStrips_pre X (routeTL X) (routeTL_mate_lo X) (fun sh => routeTL_strand X sh true)
    (fun sh => routeTL_strand X sh false)
    (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
    (turnCoords (routeEx X) (routeLetterCup X)
      (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
    (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
    (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X)
      (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1 val LeafR
    (routeStripL_leaf X) (routeExpr WF[p, hpos] PHI[p, S]) hE₀ (routeTurnCoords_strips X _)
    (routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1)
    (routeWalk_nodeLifts X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd val 1 hE₀)
  exact routeStrips_stripPairW X hT hprobes typed hlabels hLC hcaps hcups hpos hS LO TS TP _ _
    (routeOriginTable X p hpos) rfl (routeTL X) (routeEx X) HRD _ (routeTL_mate X) tl hdual hD _ _ val hpre

end Route

end CutGraph

end SymPlGH.Record.Direct
