module

public import SymPlGH.Even.Direct.Cut.CutOriginsP
public import SymPlGH.Even.Direct.Cut.CutOriginsSpec
public import SymPlGH.Even.Direct.Cut.CutOriginsLetters
public import SymPlGH.Even.Direct.Cut.CutPositionsRouteP
public import SymPlGH.Even.Direct.Cut.CutGraphCorrectRoute

/-!
# The pieces of the letters read at the keys of the route

Lemmas 14.22, 14.23 and 14.37. At the
respelled terminal state of the route:
* the letters of the value of every key of the oracle of the instrumented elimination, and of every input value, are
  the letters of the pieces at its origin, rails included (`keyLetters_route`, `inputLetters_route`);
* the program of the pieces on the data of the reads computes the pieces at every key and at every input
  (`originsReadsP_route`, `inputOriginsReadsProgram_route`), when the tables agree with the decorated replay;
* the pieces carry the parts of the compact value in order (`partNums_originPieces`), and at most `4 K + 1` of them
  carry no part at every key the program lists (`length_originsReadsP_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB WInfo NodeTablePrograms UB tableAddr sSB)
open SymPlGH.Record.Direct.JoinProg (PieceB)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits NodeWindowPrograms ExprTables RecipeTablesOK)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Bound

variable {L' : ExactFieldPresentation} {R : RecordDatum L'}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB) (tl : ℕ)
  (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
  (hL : ∀ l, listOneP.run l = listOne l)

end Bound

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

/-- **The facts of the tables of the route at the leaves of its owners, at the tables of the tracked nodes.** -/
theorem keySegFacts_tables_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b) {tb : TrackNodeTables}
    (htb : tb.Of XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) b (respellState p))
    {xt : List ((ℕ × (Word × Word)) × List (ReadSeg (RD)))} {bw K : ℕ}
    (hfacts0 : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts0 XE (routeTableSide X).NT hpos TL CO (respellState p) xt bw K r) :
    ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (respellState p) xt bw K
        (wcTabW (routeTableSide X).NT b tb.expr (respellState p))
        (iwTabW (routeTableSide X).NT tb.expr (respellState p)) r := by
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hok : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      RecipeTablesOK b (routeDeco X p) (respellState p) tb.expr r := fun v r hr => by
    have hv := lt_of_vertexAt_inr hr
    have h := htb.vertices v hv
    unfold ExprTables.VertexOK at h
    rw [hr] at h
    exact h
  intro v r hr
  obtain ⟨hcaps, hcp⟩ := wcTabW_facts P hb htb.expr hSF.ports.addrs hok hr
  exact KeySegFacts.of0 (hfacts0 v r hr)
    (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).1)
    (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).2) hcaps hcp
    (iwTabW_facts htb.expr hSF.ports.addrs hok hr)

/-- **The program of the pieces computes the pieces at the keys of the route**
(Lemmas 14.34 and 14.37), when the tables of the
tracked nodes and of the tracking elimination at the bound and the respelled state agree with the decorated replay and
the facts of the tables hold at the leaves of the owners. -/
theorem originsReadsP_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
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
    (hNT : ∀ l, ntOneP.run l = LO l) (hkd : ∀ l, kdP.run l = coreKindCode (CO l)) (B : List Unit)
    (htt : ttP.run (B, respellState p) = tracksOf (routeTableSide X).NT (routeDeco X p) (respellState p))
    (htb : (tbP.run (B, respellState p)).Of XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) b
      (respellState p))
    (hfacts0 : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts0 XE (routeTableSide X).NT hpos TL CO (respellState p) xt bw K r) :
    (originsReadsProgram railP piecesP listOneP ntOneP kdP TL xt bw K).run
        ((routeDataProgram P Q XE letterP hletter O (couponBound X) nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP
            listOneP TL
          bw).run (B, p)) =
      (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.map
        fun t => (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)
          t.2) := by
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hrailP : ∀ a, railP.run (dualLetter a) = railP.run a := fun a => by
    rw [hRP, hRP]
    exact routeRail_dual X a
  have hR : railP.run = routeRail X := funext hRP
  have hkt := rKtProgram_run P Q XE letterP hletter ttP tbP hb B p htt htb
  have hfacts := keySegFacts_tables_route X hT hprobes typed hlabels hLC hpos P hb htb hfacts0
  rw [originsReadsProgram_run railP piecesP listOneP ntOneP kdP TL xt bw K TP hrailP hP hL,
    routeDataProgram_run P Q XE letterP hletter O (couponBound X) nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP
        TL bw TP
      hrailP hP hL B p]
  simp only [hkt, leafTabProgram_run P Q (respellState p) (tbP.run (B, respellState p)).expr,
    iwTabProgram_run Q (respellState p) (tbP.run (B, respellState p)).expr]
  refine List.map_congr_left fun t _ => ?_
  rw [hR]
  exact congrArg (Prod.mk t.1) (originPieces_eqC (R := RD) (routeRail_dual X) hSF.off hNT hkd hfacts
    (fun a => congrFun (DerivedProg.derivedRa_program (fun _ => routeRecipeDatum X p) (respellState p)).symm a)
    (fun e => congrFun (DerivedProg.wrapperAddr_program (respellState p)).symm e) t.2).symm

/-- **The program of the pieces computes the pieces at the inputs of the route.** -/
theorem inputOriginsReadsProgram_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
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
    (listOneP ntOneP : Program ℕ Bool NB BB) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg (RD)))) (bw K : ℕ)
    (TP : TablePieces LO TS) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = LO l) (hNT : ∀ l, ntOneP.run l = LO l) (B : List Unit)
    (htt : ttP.run (B, respellState p) = tracksOf (routeTableSide X).NT (routeDeco X p) (respellState p))
    (htb : (tbP.run (B, respellState p)).Of XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) b
      (respellState p))
    (hfacts0 : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts0 XE (routeTableSide X).NT hpos TL CO (respellState p) xt bw K r) :
    (inputOriginsReadsProgram railP piecesP listOneP ntOneP TL bw (R := RD)).run
        ((routeDataProgram P Q XE letterP hletter O (couponBound X) nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP
            listOneP TL
          bw).run (B, p)) =
      (inputsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).map fun t =>
        (t.1, (((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
          (respellState p)).2.2.1.lookup t.1).map (inputPieces (routeTableSide X).NT (routeDeco X p) TL
            (respellState p))).getD []) := by
  have hrailP : ∀ a, railP.run (dualLetter a) = railP.run a := fun a => by
    rw [hRP, hRP]
    exact routeRail_dual X a
  have hR : railP.run = routeRail X := funext hRP
  have hkt := rKtProgram_run P Q XE letterP hletter ttP tbP hb B p htt htb
  have hfacts := keySegFacts_tables_route X hT hprobes typed hlabels hLC hpos P hb htb hfacts0
  rw [inputOriginsReadsProgram_run railP piecesP listOneP ntOneP TL bw TP hrailP hP hL,
    routeDataProgram_run P Q XE letterP hletter O (couponBound X) nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP
        TL bw TP
      hrailP hP hL B p]
  simp only [hkt, leafTabProgram_run P Q (respellState p) (tbP.run (B, respellState p)).expr,
    iwTabProgram_run Q (respellState p) (tbP.run (B, respellState p)).expr]
  have hins := insKeys_route X hT hprobes typed hlabels hLC hpos railP hRP listOneP hL hfacts
  refine (congrArg (List.map _) hins).trans ?_
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply, hR]
  have hfun := funext fun o => (inputPieces_eqC (R := RD) (rail := routeRail X) hNT hfacts
    (fun a => congrFun (DerivedProg.derivedRa_program (fun _ => routeRecipeDatum X p) (respellState p)).symm a) o).symm
  exact congrArg (fun h => (t.1, (Option.map h _).getD [])) hfun

end Route

end CutGraph

end SymPlGH.Record.Direct
