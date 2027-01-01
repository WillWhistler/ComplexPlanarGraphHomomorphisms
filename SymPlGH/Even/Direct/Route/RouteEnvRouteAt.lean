module

public import SymPlGH.Even.Direct.Route.RouteEnvRouteP
public import SymPlGH.Even.Direct.Route.RouteDecoClosed
public import SymPlGH.Even.Direct.Route.RouteLiftTables
public import SymPlGH.Even.Direct.Route.RouteOwnersCopyFree
public import SymPlGH.Even.Direct.CExprMapSig

/-!
# The parts of an entry of the route at a terminal state of the route

Lemmas 14.34 and 14.37 (Lemma 14.24): on an input of a family
whose state is a terminal state of the route, with the bound of the input covering the cuts of the circles of the
respelled state, the programs of the parts of an entry compute the parts of the route:

* `routeExprFP_route`: the compiled expression of the oracle of the decorated replay at the respelled state
  (`exprP_route`);
* `routePcFP_route`: the compressed program with the pieces and the table of its address map, at the straight-line
  program of the keys computed from the bound and the state (`routeCompactDecoWP_run`);
* `positionsFamilyP_route`: the positions with sharing hold the compact form of the instrumented elimination of the
  decorated replay (`positionsRouteP_route`);
* `routeTypingMarksFamilyP_route`: the typing starts of the compiled respelled state (`routeTypingMarksP_run`);
* `routeEntry_noCopy`: no table node of the expression of an entry is labelled COPY (`routeNoCopy_terminal`), the
  table nodes of the compiled expression with the readers at the cuts being those of the owners
  (`tablesAll_compressReplayC_owners`) and the address map keeping the labels (`tablesAll_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-! ## The table nodes under a move of the addresses -/

section Tables

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {P : ℕ → ℕ × Bool → ℕ × Bool → Prop}

/-- **Moving the addresses keeps the table nodes**, for a condition kept by the move of the ports. -/
theorem tablesAll_mapAddr (f : ℕ × Bool → ℕ × Bool) (hP : ∀ l s t, P l s t → P l (f s) (f t)) :
    ∀ c : CExpr S, c.TablesAll P → (c.mapAddr f).TablesAll P
  | .table l s t, h => hP l s t h
  | .comp a b, h => ⟨tablesAll_mapAddr f hP a h.1, tablesAll_mapAddr f hP b h.2⟩
  | .tensor a b, h => ⟨tablesAll_mapAddr f hP a h.1, tablesAll_mapAddr f hP b h.2⟩
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

end Tables

namespace CutGraph

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.JoinProg (PieceB)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits NodeWindowPrograms derivedExprTables)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits KeySLPOK termKey slpChains compactDecoW phiTableW)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {Xi : Type} (enc : BitEncoding Xi) (stP : Program Xi MacroState enc macroStateBits) (cB eB : ℕ)

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The compiled expression of an entry at the route** (Lemmas 14.34 and 14.37): at an input whose
state is a terminal state
of the route under the hypotheses of `exprP_route`, at a bound `B` of the input covering the cuts of the circles of the
respelled state, the program of the expression computes the compiled expression of the oracle of the decorated replay
of the route at the respelled state. -/
theorem routeExprFP_route (x : Xi) {p : MacroState} (hp : stP.run x = p) (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : NodeWindowPrograms (routeTableSide X).NT b)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (hletter : ∀ x, letterP.run x = ((XE).letterOf x).val)
    {I : OrbitIds LO TS (routeRail X)} (O : OrbitIdPrograms I)
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hRP : ∀ a, railP.run a = routeRail X a)
    (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = LO l) (kdP : Program ℕ ℕ NB NB)
    (hkd : ∀ l, kdP.run l = coreKindCode (CO l)) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg (RD)))) (bw K : ℕ)
    (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding CompileProg.sSB))
    (B : List Unit) (hBx : List.replicate (cB * (enc.size x + 1) ^ eB) () = B)
    (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length)
    (hS : stsP.run (B, respellState p) =
      resetLabelStarts (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p))
    (hF : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts (XE) (routeTableSide X).NT (routeDeco X p) hpos TL CO (respellState p) xt bw K
        (wcTabW (routeTableSide X).NT b (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p))
        (iwTabW (routeTableSide X).NT (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p)) r) :
    (routeExprFP P Q (XE) letterP hletter O railP listOneP kdP TL xt bw K stsP enc stP cB eB).run x =
      (decoFinalW (XE) (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 := by
  rw [routeExprFP_run P Q (XE) letterP hletter O railP listOneP kdP TL xt bw K stsP enc stP cB eB x, hp, hBx]
  exact exprP_route X hT hprobes typed hlabels hLC hpos P hb Q letterP hletter O railP hRP listOneP hL kdP hkd xt bw K
    stsP B hB hS hF

/-- **The input of the compressed program of an entry at the route**: at an input whose state is a terminal state of
the route with its owner labels and label components, at a bound `B` of the input covering the cuts of the circles of
the respelled state, the bound, the respelled state and the cuts of the recipe datum of the route. -/
theorem routePcInProgram_route (x : Xi) {p : MacroState} (hp : stP.run x = p) (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {I : OrbitIds LO TS (routeRail X)} (O : OrbitIdPrograms I)
    (B : List Unit) (hBx : List.replicate (cB * (enc.size x + 1) ^ eB) () = B)
    (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length) :
    (routePcInProgram O enc stP cB eB).run x = (B, respellState p, (routeRecipeDatum X p).cuts) := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hcuts := circleCutsProgram_run O (routeRail_dual X) (circleTyped_of_segFacts hB0.segs hB0.once) hB
  have hc : circleCuts LO TS (routeRail X) (respellState p) = (routeRecipeDatum X p).cuts := rfl
  rw [routePcInProgram_run, hp, hBx, hcuts, hc]

/-- **The compressed program with the pieces and the table of its address map of an entry at the route**
(Lemma 14.34): at an input whose state is a terminal state of the route with its owner labels and
label components, for a
program `keyP` of a straight-line program of the keys of the recipe words, at a bound `B` of the input covering the cuts
of the circles of the respelled state and the intervals of copies of the program, the programs of the parts compute the
compressed program with the pieces and the table of its address map at the cuts of the circles. -/
theorem routePcFP_route (x : Xi) {p : MacroState} (hp : stP.run x = p) (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {I : OrbitIds LO TS (routeRail X)} (O : OrbitIdPrograms I)
    (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
    (B : List Unit) (hBx : List.replicate (cB * (enc.size x + 1) ^ eB) () = B)
    (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length)
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) (keyP.run (B, respellState p)))
    (hBk : ((keyP.run (B, respellState p)).2.1.map fun r => r.2.2).sum ≤ B.length) :
    (routePcFP O keyP enc stP cB eB).run x =
        compactDecoW (respellState p) (slpChains (respellState p) (keyP.run (B, respellState p)))
          (routeRecipeDatum X p).cuts ∧
      (routePhiFP O keyP enc stP cB eB).run x =
        phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
          (slpChains (respellState p) (keyP.run (B, respellState p))) (routeRecipeDatum X p).cuts := by
  rw [routePcFP_run, routePhiFP_run, routePcInProgram_route X enc stP cB eB x hp hT hprobes typed hlabels hLC O B hBx hB,
    KeyRuns.routeCompactDecoWP_run X keyP B hS hBk]
  exact ⟨rfl, rfl⟩

/-- **The expression of an entry at the route expands to a closed expression over the compressed program**
(Lemma 14.34): at an input whose state is a terminal state of the route under the hypotheses of
`routeExprFP_route` and `routePcFP_route`, for any positions with sharing `Sh`, the compiled expression of the
decorated
replay with its ports moved by the address map expands over the compressed program as over the decorated replay
(`expandVars_routeExpr_decoFinalW`, the ports moved by `routeCompactDecoWP_ports`), where it is closed
(`routeDeco_compileC_closed`). -/
theorem routeEntry_closed (x : Xi) {p : MacroState} (hp : stP.run x = p) (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : NodeWindowPrograms (routeTableSide X).NT b)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (hletter : ∀ x, letterP.run x = ((XE).letterOf x).val)
    {I : OrbitIds LO TS (routeRail X)} (O : OrbitIdPrograms I)
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hRP : ∀ a, railP.run a = routeRail X a)
    (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = LO l) (kdP : Program ℕ ℕ NB NB)
    (hkd : ∀ l, kdP.run l = coreKindCode (CO l)) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg (RD)))) (bw K : ℕ)
    (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding CompileProg.sSB))
    (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
    (B : List Unit) (hBx : List.replicate (cB * (enc.size x + 1) ^ eB) () = B)
    (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length)
    (hS : stsP.run (B, respellState p) =
      resetLabelStarts (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p))
    (hF : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts (XE) (routeTableSide X).NT (routeDeco X p) hpos TL CO (respellState p) xt bw K
        (wcTabW (routeTableSide X).NT b (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p))
        (iwTabW (routeTableSide X).NT (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p)) r)
    (hSk : KeySLPOK (respellState p) (termKey LO TS (respellState p)) (keyP.run (B, respellState p)))
    (hBk : ((keyP.run (B, respellState p)).2.1.map fun r => r.2.2).sum ≤ B.length) (Sh : SharedPositions (RD)) :
    ∃ (e : OExpr (RD).signature [] []) (ps : List ℕ),
      CExpr.expandVars (XE) (eraseDecorated (compactProg Sh ((routePcFP O keyP enc stP cB eB).run x)))
        (routeExpr ((routeExprFP P Q (XE) letterP hletter O railP listOneP kdP TL xt bw K stsP enc stP cB eB).run x)
          ((routePhiFP O keyP enc stP cB eB).run x)) = some (⟨[], [], e⟩, ps) := by
  obtain ⟨e, ps, h⟩ := routeDeco_compileC_closed X hT hprobes typed hlabels hLC
  refine ⟨e, ps, ?_⟩
  rw [routeExprFP_route X enc stP cB eB x hp hT hprobes typed hlabels hLC hpos P hb Q letterP hletter O railP hRP
    listOneP hL kdP hkd xt bw K stsP B hBx hB hS hF, routePcFP_run, routePhiFP_run,
    routePcInProgram_route X enc stP cB eB x hp hT hprobes typed hlabels hLC O B hBx hB]
  have hW := KeyRuns.routeCompactDecoWP_ports X hT hprobes typed hlabels hLC keyP B hSk hBk
  have h1 := expandVars_routeExpr_decoFinalW (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
    (XE) TT hpos TL CO (routeRail X) (routeTableSide_listOneNode X) Sh
    (Pc := ((KeyRuns.compactDecoWP keyP).run (B, respellState p, (routeRecipeDatum X p).cuts)).1)
    (tab := ((KeyRuns.compactDecoWP keyP).run (B, respellState p, (routeRecipeDatum X p).cuts)).2) hW
  refine h1.trans ?_
  have h2 : (decoFinalW (XE) (routeTableSide X).NT TT
      (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p) hpos TL CO (routeRail X) (respellState p)).1 =
      compressReplayC (XE) (routeTableSide X).NT TT
        (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).progOf
        (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).addrOf
        (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).raOf
        (decoCapOf (routeTableSide X).NT (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p))
        (respellState p) :=
    finalW_fst (XE) (routeTableSide X).NT TT _ _ _ _ _ _ _ _ _ (respellState p)
  exact (congrArg (CExpr.expandVars (XE) _) h2).trans h

open Classical in
/-- **The typing starts of an entry at the route** (Lemma 14.34): at an input whose state is a terminal
state of the route under the hypotheses of `routeTypingMarksP_run`, at a bound `B` of the input, the program of the
typing starts of the family computes the starts of the compiled respelled state with the typing starts of its
vertices. -/
theorem routeTypingMarksFamilyP_route (x : Xi) {p : MacroState} (hp : stP.run x = p) (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hs : routeShapes X p) {K : Type} [Field K] [StarRing K] (X' : CompressedExpansion (RD).signature)
    (T' : ReplayTable K) (hpos : ∀ a, 0 < (RD).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : NodeWindowPrograms (routeTableSide X).NT b) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (hletter : ∀ x, letterP.run x = (X'.letterOf x).val)
    {I : OrbitIds LO TS (routeRail X)} (O : OrbitIdPrograms I)
    (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
    (nslP : Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
      (listBitEncoding CompileProg.sSB))
    (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
    (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
    (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = LO l)
    (B : List Unit) (hBx : List.replicate (cB * (enc.size x + 1) ^ eB) () = B)
    (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length)
    (hlegs : ∀ s, s ∈ (legsRP.run (respellState p)).map Prod.fst ↔ LegStart LO TS (routeRail X) (respellState p) s)
    (hnsl : ∀ lab, (∃ y ∈ drawingStarts (respellState p), positionLabel (respellState p) y = some lab) →
      (lab ∈ nslP.run (respellState p, legsRP.run (respellState p)) ↔
        (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (htt : ttP.run (B, respellState p) = tracksOf (routeTableSide X).NT (routeDeco X p) (respellState p))
    (htb : (tbP.run (B, respellState p)).Of X' (routeTableSide X).NT T' (routeDeco X p) hpos TL CO (routeRail X) b
      (respellState p))
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel (RD) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    (routeTypingMarksFamilyProgram P Q X' letterP hletter O legsRP nslP ttP tbP listOneP enc stP cB eB).run x =
      (finalM X' (routeTableSide X).NT T' (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts
        nodeTurns nodeCarried (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p)) (respellState p)).2.1 := by
  rw [routeTypingMarksFamilyProgram_run P Q X' letterP hletter O legsRP nslP ttP tbP listOneP enc stP cB eB x, hp, hBx]
  exact routeTypingMarksP_run hT hprobes typed hlabels hLC hs X' T' hpos P hb Q letterP hletter O legsRP nslP ttP tbP
    listOneP hL B hB hlegs hnsl htt htb nodePorts nodeTurns nodeCarried

end Route

end CutGraph

end SymPlGH.Record.Direct
