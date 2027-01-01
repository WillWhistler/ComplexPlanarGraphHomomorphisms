module

public import SymPlGH.Even.Direct.Cut.CutPositionsRouteP
public import SymPlGH.Even.Direct.Route.RouteStartsRoute

/-!
# The positions with sharing of the route are the build of the reads of its cut graph

See Lemmas 14.34 and 14.37.

The program of the positions with sharing outputs, on data agreeing with the respelled terminal state of the route, the
positions with sharing built off the reads of its cut graph (`positionsP_route_build`); so does the program of the
positions with sharing of the route, for the starts list of its starts program and the read lists of its reads program
(`positionsRouteP_build`), which agree with the state (`positionsRouteP_starts`, `positionsRouteP_reads`). These are
the positions with sharing `routeBuild` of `routeStartFacts_route`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB WInfo NodeTablePrograms UB cutsB sSB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Record.Direct.JoinProg (PieceB)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits trackNodesProgram trackNodesProgram_run_of
  tnTupleProgram tnTupleProgram_run NodeWindowPrograms ExprTables RecipeTablesOK)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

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

/-- **The program of the positions with sharing outputs the build of the reads of the cut graph of the route**
(Lemmas 14.34 and 14.37): on data agreeing with its respelled terminal state. -/
theorem positionsP_route_build {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hs : routeShapes X p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hRP : ∀ a, railP.run a = routeRail X a)
    (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
    (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB)
    (xt : List ((ℕ × (Word × Word)) × List (ReadSeg ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))))) (bw K : ℕ)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = (routeTableSide X).NT.listOne l)
    (hNT : ∀ l, ntOneP.run l = (routeTableSide X).NT.listOne l)
    (hkd : ∀ l, kdP.run l =
      coreKindCode (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l))
    (x : CSIn) (hx : x.1 = respellState p) (wct iwt : List (ℕ × ℕ)) (ins : List ℕ)
    (cl : List (MemberRead × (ℕ × ℕ × Bool) × ℕ))
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) (rdOf x.2.2.2.2.2.2.2))
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)
      x.2.2.2.2.2.1)
    (hsls : x.2.2.2.2.2.2.1 = x.2.2.2.2.2.1.map fun s =>
      ((endLetter (routeDeco X p) (respellState p) s).1, (endLetter (routeDeco X p) (respellState p) s).2.1))
    (hleaf : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ e ∈ leavesOf r, leafL x.2.1 e =
        (nVC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
            ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) e,
          rtC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
            ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) e))
    (hvoff : x.2.2.1 = (finalKt ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).2.2.2.2)
    (hkeys : x.2.2.2.1 = (finalKt ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).2.2.1)
    (hcs : x.2.2.2.2.1 = circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p))
    (hfacts : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p) xt bw K
        wct iwt r)
    (hins : ins = (inputsOf ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).map Prod.fst)
    (hcl : cl = (finalKt ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).2.2.2.1) :
    (positionsP railP piecesP listOneP ntOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw K).run
        (x, (wct, (iwt, (ins, cl)))) =
      (cutReadsOf ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)
        TP x.2.2.2.2.2.1 (rdOf x.2.2.2.2.2.2.2)).build := by
  obtain ⟨P, y⟩ := x
  simp only at hx
  subst hx
  have hRP' : railP.run = routeRail X := funext hRP
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hoff := routeCut_carriedOffAt hT hprobes hB.segs hSF.ports typed hs
    ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTable X (routeTyping X)) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  have hF4 := routeCut_carriedOff hT hprobes hB.segs hSF.ports hSF.rails typed hs
    ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTable X (routeTyping X)) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v _ r hr a ha => (hfacts v r hr).seg a ha
  have hR := realizes_cutSystemOf (TP := TP) hseg hss hrd hC (partnersClosed_route X hT hprobes typed hlabels hLC)
    hSF.ports hSF.rails hSF.off
  have key := positionsP_run railP piecesP listOneP ntOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw
    K TP (fun a => by rw [hRP, hRP]; exact routeRail_dual X a) hP hL (respellState p, y) wct iwt ins cl
    hSF.ports (hRP' ▸ hSF.rails) (hRP' ▸ hSF.off) hrd (hRP' ▸ hss) hsls hleaf (hRP' ▸ hvoff)
    (hRP' ▸ hkeys) (hRP' ▸ hcs) (hRP' ▸ hR.wf) hNT hkd (hRP' ▸ hfacts) (hRP' ▸ hins) (hRP' ▸ hcl) (hRP' ▸ hoff)
    (hRP' ▸ fun c hc => hF4 c hc (hoff c hc))
  rw [hRP'] at key
  exact key

/-- **The program of the positions with sharing of the route outputs the build of the reads of its cut graph**
(Lemmas 14.34 and 14.37): for the starts list of its starts program and the read lists of its reads program. -/
theorem positionsRouteP_build {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hs : routeShapes X p) (hpos : ∀ a, 0 < (RD).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : NodeWindowPrograms (routeTableSide X).NT b)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (hletter : ∀ x, letterP.run x = ((XE).letterOf x).val)
    {I : OrbitIds LO TS (routeRail X)} (O : OrbitIdPrograms I)
    (cutsRP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × StartRep)) circleInB
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)))
    (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
    (nsP : Program StIn (List StrandStart) stInB (listBitEncoding sSB))
    (rsP : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
      (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))))
    (slsProgram : Program (MacroState × List (CEnd × StartRep)) SLT (prodBitEncoding macroStateBits cERLB) sLetB)
    (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
    (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hRP : ∀ a, railP.run a = routeRail X a)
    (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
    (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB)
    (xt : List ((ℕ × (Word × Word)) × List (ReadSeg (RD)))) (bw K : ℕ) (TP : TablePieces LO TS)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hL : ∀ l, listOneP.run l = LO l)
    (hNT : ∀ l, ntOneP.run l = LO l) (hkd : ∀ l, kdP.run l = coreKindCode (CO l))
    (B : List Unit) (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length)
    (hcutsR : ∀ y, y ∈ (cutsRP.run (B, respellState p)).map Prod.fst ↔
      y ∈ circleCuts LO TS (routeRail X) (respellState p))
    (hlegs : ∀ s, s ∈ (legsRP.run (respellState p)).map Prod.fst ↔ LegStart LO TS (routeRail X) (respellState p) s)
    (hns : ∀ x lab, positionLabel (respellState p) x = some lab →
      (lab ∈ (nsP.run (respellState p, (cutsRP.run (B, respellState p), legsRP.run (respellState p)))) ↔
        (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (hrs : ∀ v < (respellState p).1.2.2.length, ∀ k < (vertexAt (respellState p) v).2.length,
      rdOf (rsP.run (respellState p)) v k = portResetsOf (routeTableSide X).NT (routeDeco X p) (respellState p) v k)
    (hsls : slsProgram.run (respellState p, startsRepList (nsP.run (respellState p, (cutsRP.run (B, respellState p),
        legsRP.run (respellState p))))
        (respellState p) (cutsRP.run (B, respellState p)) (legsRP.run (respellState p))) =
      (startsRepList (nsP.run (respellState p, (cutsRP.run (B, respellState p), legsRP.run (respellState p))))
          (respellState p)
        (cutsRP.run (B, respellState p)) (legsRP.run (respellState p))).map fun sr =>
        ((endLetter (routeDeco X p) (respellState p) sr.1).1, (endLetter (routeDeco X p) (respellState p) sr.1).2.1))
    (htt : ttP.run (B, respellState p) = tracksOf (routeTableSide X).NT (routeDeco X p) (respellState p))
    (htb : (tbP.run (B, respellState p)).Of XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) b
      (respellState p))
    (hfacts0 : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts0 XE (routeTableSide X).NT hpos TL CO (respellState p) xt bw K r) :
    (positionsRouteProgram P Q XE letterP hletter O (couponBound X) nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP
        ntOneP kdP TL xt bw K).run (B, p) =
      (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS (respellState p) TP
        ((startsRepList (nsP.run (respellState p, (cutsRP.run (B, respellState p), legsRP.run (respellState p))))
            (respellState p)
          (cutsRP.run (B, respellState p)) (legsRP.run (respellState p))).map Prod.fst)
        (rdOf (rsP.run (respellState p)))).build := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hcsrun : (circleCutsProgram O).run (B, respellState p) = circleCuts LO TS (routeRail X) (respellState p) :=
    circleCutsProgram_run O (routeRail_dual X) (circleTyped_of_segFacts hB0.segs hB0.once) hB
  have hstarts : (rStartsRP (couponBound X) nsP cutsRP legsRP).run (B, p) =
      startsRepList (nsP.run (respellState p, (cutsRP.run (B, respellState p), legsRP.run (respellState p))))
          (respellState p)
        (cutsRP.run (B, respellState p)) (legsRP.run (respellState p)) := by
    simp only [rStartsRP, rStProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      respellStateProgram_run]
    exact startsProgram_route X hT hprobes typed hlabels hLC nsP _ _
  have hkt : (rKtProgram P Q XE letterP hletter ttP tbP).run (B, p) =
      finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) :=
    rKtProgram_run P Q XE letterP hletter ttP tbP hb B p htt htb
  have hok : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      RecipeTablesOK b (routeDeco X p) (respellState p) (tbP.run (B, respellState p)).expr r := fun v r hr => by
    have hv := lt_of_vertexAt_inr hr
    have h := htb.vertices v hv
    unfold ExprTables.VertexOK at h
    rw [hr] at h
    exact h
  have hrailP : ∀ a, railP.run (dualLetter a) = railP.run a := fun a => by
    rw [hRP, hRP]
    exact routeRail_dual X a
  have hdata := routeDataProgram_run P Q XE letterP hletter O (couponBound X) nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP
    listOneP TL bw TP hrailP hP hL B p
  have hlt := leafTabProgram_run P Q (respellState p) (tbP.run (B, respellState p)).expr
  have hiwt := iwTabProgram_run Q (respellState p) (tbP.run (B, respellState p)).expr
  simp only [positionsRouteProgram, Program.comp_run]
  rw [hdata, hstarts, hkt, hcsrun, hlt, hiwt]
  apply positionsP_route_build X hT hprobes typed hlabels hLC hs hpos railP hRP piecesP listOneP ntOneP kdP xt bw K TP
    hP hL hNT hkd
  · rfl
  · intro v hv k hk i hi
    rw [hrs v hv k hk]
    exact resetList_spec hSF.unit hSF.len v hv k hk i hi
  · show StartsList _ _ _ _ _ _ ((startsRepList _ _ _ _).map Prod.fst)
    rw [map_fst_startsRepList hns]
    exact startsList_spec hSF hcutsR hlegs
  · show slsProgram.run _ = ((startsRepList _ _ _ _).map Prod.fst).map _
    rw [hsls, List.map_map]
    rfl
  · exact leafTabW_leafL P hb htb.expr hSF.ports.addrs hok
  · rfl
  · rfl
  · rfl
  · intro v r hr
    obtain ⟨hcaps, hcp⟩ := wcTabW_facts P hb htb.expr hSF.ports.addrs hok hr
    exact KeySegFacts.of0 (hfacts0 v r hr)
      (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).1)
      (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).2) hcaps hcp
      (iwTabW_facts htb.expr hSF.ports.addrs hok hr)
  · refine insKeys_route X hT hprobes typed hlabels hLC hpos railP hRP listOneP hL (xt := xt) (bw := bw) (K := K)
      (fun v r hr => ?_)
    obtain ⟨hcaps, hcp⟩ := wcTabW_facts P hb htb.expr hSF.ports.addrs hok hr
    exact KeySegFacts.of0 (hfacts0 v r hr)
      (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).1)
      (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).2) hcaps hcp
      (iwTabW_facts htb.expr hSF.ports.addrs hok hr)
  · rfl

/-- **The starts list of the starts program of the route agrees with its respelled terminal state** (Lemma 14.34). -/
theorem positionsRouteP_starts {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (cutsRP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × StartRep)) circleInB
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)))
    (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB) (B : List Unit)
    (ns : List StrandStart) (hns : ∀ x lab, positionLabel (respellState p) x = some lab →
      (lab ∈ ns ↔
        (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (hcutsR : ∀ y, y ∈ (cutsRP.run (B, respellState p)).map Prod.fst ↔
      y ∈ circleCuts LO TS (routeRail X) (respellState p))
    (hlegs : ∀ s, s ∈ (legsRP.run (respellState p)).map Prod.fst ↔ LegStart LO TS (routeRail X) (respellState p) s) :
    StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p)
      ((startsRepList ns (respellState p) (cutsRP.run (B, respellState p)) (legsRP.run (respellState p))).map
        Prod.fst) := by
  rw [map_fst_startsRepList hns]
  exact startsList_spec (startsFacts_route X hT hprobes typed hlabels hLC) hcutsR hlegs

/-- **The read lists of the reads program of the route agree with its respelled terminal state** (Lemma 14.34). -/
theorem positionsRouteP_reads {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (rsP : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))))
    (hrs : ∀ v < (respellState p).1.2.2.length, ∀ k < (vertexAt (respellState p) v).2.length,
      rdOf (rsP.run (respellState p)) v k = portResetsOf (routeTableSide X).NT (routeDeco X p) (respellState p) v k) :
    ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) (rdOf (rsP.run (respellState p))) := by
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  intro v hv k hk i hi
  rw [hrs v hv k hk]
  exact resetList_spec hSF.unit hSF.len v hv k hk i hi

end Route

end CutGraph

end SymPlGH.Record.Direct
