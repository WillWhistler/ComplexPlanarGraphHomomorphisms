module

public import SymPlGH.Even.Direct.Cut.CutPositionsProgram
public import SymPlGH.Even.Direct.Cut.CutGraphCorrectRoute
public import SymPlGH.Even.Direct.Cut.CutGraphRouteStrips
public import SymPlGH.Even.Direct.Cut.CutStartsRoute
public import SymPlGH.Even.Direct.Route.RouteCutCarriedOff
public import SymPlGH.Even.Direct.Cut.CutPartnersClosed
public import SymPlGH.Even.Direct.Cut.CutLeafTable
public import SymPlGH.Even.Direct.TrackElimProgram
public import SymPlGH.Even.Direct.TrackNodesProgram
public import SymPlGH.Even.Direct.CircleCutsProgram
public import SymPlGH.Even.Direct.Cut.CutStartsSize
public import SymPlGH.Even.Direct.Cut.CutReadsProgram
public import SymPlGH.Even.Direct.Replay.ReplayRespellProgram
public import SymPlGH.Even.Direct.Cut.CutInputsProgram
public import SymPlGH.Even.Direct.Cut.CutInputsKeys

/-!
# The program of the positions with sharing of the route

See Lemmas 14.34 and 14.37. From a unary bound and a
state one program computes the positions with sharing of the respelled state (`routeDataProgram`, `positionsRouteProgram`): the
respelled state; the cuts of the circles inside its owners below the bound (`circleCutsProgram`); the starting ends with
their representatives (`startsProgram`) and their letters; the reset read lists (the program `rsP`); the tracking
elimination on
its tables and tracked nodes (`trackElimProgram`, `trackNodesProgram`); the tables of the leaves and of their word nodes
at the tables of the expressions (`leafTabP`); the keys of the inputs (`insKeysProgram`); then the positions with sharing on
these data (`positionsP`). For the states of a family the bound is the unary budget `c · (size + 1)^e` of the input
(`positionsFamilyProgram`), which covers the cuts of the circles when their number is polynomial in the size of the input
(`circleCuts_le_budget`, the count of Lemma 14.23). At the route, when the bound covers the cuts of the circles, the
tables agree with the decorated replay and the programs of the cut representatives, the free legs and the letters at
the starts compute theirs, its output holds the compact form of the instrumented elimination (`positionsRouteP_route`):
the keys listed are the keys of the inputs (`insKeys_route`), and the recipe words of the owners have one segment per
letter at their addresses (`recipeWords_route`).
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

/-! ## The data of the reads from the programs of the tables -/

section Data

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b) (Xc : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (hletter : ∀ x, letterP.run x = (Xc.letterOf x).val)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {I : OrbitIds listOne tsrc rail}
  (O : OrbitIdPrograms I) (B0 : ℕ) (nsP : Program StIn (List StrandStart) stInB (listBitEncoding sSB))
  (rsP : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))))
  (cutsRP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × StartRep)) circleInB
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)))
  (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
  (slsProgram : Program (MacroState × List (CEnd × StartRep)) SLT (prodBitEncoding macroStateBits cERLB) sLetB)
  (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
  (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP : Program ℕ Bool NB BB) (tl bw : ℕ)

/-- The respelled state of the input. -/
def rStProgram : Program (List Unit × MacroState) MacroState circleInB macroStateBits :=
  respellStateProgram.comp (projectSecond UB macroStateBits)

/-- The bound with the respelled state of the input. -/
def rBP : Program (List Unit × MacroState) (List Unit × MacroState) circleInB circleInB :=
  (projectFirst UB macroStateBits).fanout rStProgram

/-- The starting ends of the respelled state with their representatives. -/
def rStartsRP : Program (List Unit × MacroState) (List (CEnd × StartRep)) circleInB cERLB :=
  (startsProgram B0 nsP).comp (rStProgram.fanout ((cutsRP.comp ((projectFirst UB macroStateBits).fanout rStProgram)).fanout
    (legsRP.comp rStProgram)))

/-- The tracked tables of the respelled state, at the bound. -/
def rTbProgram : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits := tbP.comp rBP

/-- The tracking elimination of the respelled state. -/
def rKtProgram : Program (List Unit × MacroState) (NodeKt R) circleInB (nodeKtBits R) :=
  (trackElimProgram R).comp ((ttP.comp rBP).fanout
    ((trackNodesProgram P Q Xc letterP hletter).comp (rStProgram.fanout (rTbProgram tbP))))

/-- The tables of the leaves and of their word nodes of the respelled state. -/
def rLtProgram : Program (List Unit × MacroState) (LTT × List (ℕ × ℕ)) circleInB (prodBitEncoding lTB PLB) :=
  (leafTabP P Q).comp (rStProgram.fanout ((projectFirst _ _).comp (tnTupleProgram.comp (rStProgram.fanout (rTbProgram tbP)))))

/-- The table of input words of the respelled state. -/
def rIwProgram : Program (List Unit × MacroState) (List (ℕ × ℕ)) circleInB PLB :=
  (iwTabProgram Q).comp (rStProgram.fanout ((projectFirst _ _).comp (tnTupleProgram.comp (rStProgram.fanout (rTbProgram tbP)))))

/-- **The data of the reads of the respelled state from the programs of the tables**, input `(bound, state)`. -/
def routeDataProgram : Program (List Unit × MacroState) ReadsIn circleInB readsInB :=
  let st := rStProgram
  let kt := rKtProgram P Q Xc letterP hletter ttP tbP
  let ltw := rLtProgram P Q tbP
  let iw := rIwProgram Q tbP
  let ssR := rStartsRP B0 nsP cutsRP legsRP
  let ss : Program _ (List CEnd) circleInB (listBitEncoding cEndBits) := mapWithProgram ssR (fstK (entProgram cERB))
  let x : Program _ CSIn circleInB cSInB :=
    st.fanout ((fstK ltw).fanout ((sndK (sndK (sndK (sndK kt)))).fanout ((fstK (sndK (sndK kt))).fanout
      (((circleCutsProgram O).comp ((projectFirst UB macroStateBits).fanout st)).fanout (ss.fanout
        ((slsProgram.comp (st.fanout ssR)).fanout (rsP.comp st)))))))
  x.fanout ((sndK ltw).fanout (iw.fanout (((insKeysProgram (R := R) railP piecesP listOneP tl bw).comp
    (x.fanout ((sndK ltw).fanout iw))).fanout (fstK (sndK (sndK (sndK kt)))))))

variable {listOne' : ℕ → Bool} {tsrc' : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne' tsrc')
  (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
  (hL : ∀ l, listOneP.run l = listOne' l)

include hrail hP hL in
/-- Running the route data program returns the respelled state with its route data. -/
theorem routeDataProgram_run (B : List Unit) (p : MacroState) :
    (routeDataProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP tl bw).run (B,
        p) =
      ((respellState p, ((leafTabP P Q).run (respellState p, (tbP.run (B, respellState p)).expr)).1,
        ((rKtProgram P Q Xc letterP hletter ttP tbP).run (B, p)).2.2.2.2,
        ((rKtProgram P Q Xc letterP hletter ttP tbP).run (B, p)).2.2.1,
        (circleCutsProgram O).run (B, respellState p),
        ((rStartsRP B0 nsP cutsRP legsRP).run (B, p)).map Prod.fst,
        slsProgram.run (respellState p, (rStartsRP B0 nsP cutsRP legsRP).run (B, p)),
        rsP.run (respellState p)),
        ((leafTabP P Q).run (respellState p, (tbP.run (B, respellState p)).expr)).2,
        (iwTabProgram Q).run (respellState p, (tbP.run (B, respellState p)).expr),
        ((rKtProgram P Q Xc letterP hletter ttP tbP).run (B, p)).2.2.1.flatMap fun t =>
          if (inputSegOfC (R := R) railP.run (respellState p) listOneP.run tl
            ((leafTabP P Q).run (respellState p, (tbP.run (B, respellState p)).expr)).2
            ((iwTabProgram Q).run (respellState p, (tbP.run (B, respellState p)).expr)) t.2).isSome then [t.1] else [],
        ((rKtProgram P Q Xc letterP hletter ttP tbP).run (B, p)).2.2.2.1) := by
  simp only [routeDataProgram, rLtProgram, rIwProgram, rTbProgram, rBP, rStProgram, Program.fanout_run, Program.comp_run, fstK_run, sndK_run,
    mapWithProgram_run,
    entProgram_run, projectFirst_run, projectSecond_run, respellStateProgram_run, tnTupleProgram_run, TrackNodeTables.toTuple]
  rw [insKeysProgram_run (R := R) railP piecesP listOneP tl bw TP hrail hP hL]

/-- **The run of the tracking elimination of the respelled state**: the final tracked nodes of the decorated replay,
when the tables of the tracking elimination and of the tracked nodes at the bound and the respelled state are those of
the decorated replay. -/
theorem rKtProgram_run {K : Type} [Field K] [StarRing K] (hb : 1 ≤ b) {T : ReplayTable K} {Dd : ReplayDeco}
    {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rl : Letter → Bool}
    (B : List Unit) (p : MacroState) (htt : ttP.run (B, respellState p) = tracksOf NT Dd (respellState p))
    (htb : (tbP.run (B, respellState p)).Of Xc NT T Dd hpos transportLabel coreOf rl b (respellState p)) :
    (rKtProgram P Q Xc letterP hletter ttP tbP).run (B, p) =
      finalKt Xc NT T Dd hpos transportLabel coreOf rl (respellState p) := by
  simp only [rKtProgram, rTbProgram, rBP, rStProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    respellStateProgram_run]
  rw [trackElimProgram_run, htt, trackNodesProgram_run_of P Q Xc letterP hletter hb htb]
  exact (finalKt_tracks _ _ _ _ _ _ _ _ _).symm

end Data

/-! ## The program of the positions with sharing -/

section Positions

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b) (Xc : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (hletter : ∀ x, letterP.run x = (Xc.letterOf x).val)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {I : OrbitIds listOne tsrc rail}
  (O : OrbitIdPrograms I) (B0 : ℕ) (nsP : Program StIn (List StrandStart) stInB (listBitEncoding sSB))
  (rsP : Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
    (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))))
  (cutsRP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × StartRep)) circleInB
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) startRepBits)))
  (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
  (slsProgram : Program (MacroState × List (CEnd × StartRep)) SLT (prodBitEncoding macroStateBits cERLB) sLetB)
  (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
  (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB) (tl : ℕ)
  (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

/-- **The program of the positions with sharing of a state**, input `(bound, state)`: the data of the reads of the
respelled state from the programs of the tables, then the positions with sharing on them. -/
def positionsRouteProgram : Program (List Unit × MacroState) (SharedPositions R) circleInB (sharedPositionsBits R) :=
  (positionsP railP piecesP listOneP ntOneP kdP tl xt bw K).comp
    (routeDataProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP tl bw)

/-- **The program of the positions with sharing of the states of a family**, input `x`: the unary bound
`c · (size + 1)^e` of the input and the state of the input, then the positions with sharing of that state. -/
def positionsFamilyProgram {Xi : Type} (enc : BitEncoding Xi) (stP : Program Xi MacroState enc macroStateBits) (c e : ℕ) :
    Program Xi (SharedPositions R) enc (sharedPositionsBits R) :=
  (positionsRouteProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP kdP tl
      xt
    bw K).comp ((budgetProgram enc c e).fanout stP)

/-- Running the positions family program returns the positions with sharing of the route. -/
theorem positionsFamilyProgram_run {Xi : Type} (enc : BitEncoding Xi) (stP : Program Xi MacroState enc macroStateBits)
    (c e : ℕ) (x : Xi) :
    (positionsFamilyProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP kdP
        tl
      xt bw K enc stP c e).run x =
      (positionsRouteProgram P Q Xc letterP hletter O B0 nsP rsP cutsRP legsRP slsProgram ttP tbP railP piecesP listOneP ntOneP
          kdP tl
        xt bw K).run (List.replicate (c * (enc.size x + 1) ^ e) (), stP.run x) := by
  simp only [positionsFamilyProgram, Program.comp_run, Program.fanout_run, budgetProgram_run]

end Positions

/-! ## The facts of the tables at the leaves of an owner -/

section Facts0

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The facts of the tables at the leaves of an owner recipe**: the words of the coupons of the other tables of list
`1` have at most `bw` letters and the finite table holds the segments of the tables at them; the target words of the
leaves of the cores have at most `K` letters. -/
structure KeySegFacts0 (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
    (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (p : MacroState)
    (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ) (r : Recipe) : Prop where
  table : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l ≠ transportLabel →
    coreKindCode (coreOf l) = 0 → (p.1.1.word s).length ≤ bw ∧ (p.1.1.word t).length ≤ bw ∧
      xt.lookup (l, (p.1.1.word s, p.1.1.word t)) = (X.table l (p.1.1.word s) (p.1.1.word t)).map fun e =>
        (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit
  leaf : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → coreKindCode (coreOf l) = 2 → (p.1.1.word t).length ≤ K

/-- The key segment facts from their numeric form. -/
theorem KeySegFacts.of0 {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
    {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {p : MacroState}
    {xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))} {bw K : ℕ} {wct iwt : List (ℕ × ℕ)} {r : Recipe}
    (h : KeySegFacts0 X NT hpos transportLabel coreOf p xt bw K r)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    (hwd : ∀ a ∈ r.addresses, portWordAt (Dd.words p) (Dd.raOf p a, false) = p.1.1.word a)
    (hcaps : ∀ w, Expr.cap w ∈ leavesOf r → (wct.lookup w).getD 0 = 4 * (Dd.cutsAt p w).length + 1)
    (hcp : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → (wct.lookup t).getD 0 = wcR NT Dd p (.coupon l s t))
    (hiw : ∀ l s t, Expr.coupon l s t ∈ leavesOf r →
      (iwt.lookup t).getD 0 = inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)) :
    KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r :=
  ⟨hseg, hwd, h.table, h.leaf, hcaps, hcp, hiw⟩

/-- A list of singletons at a condition is the list of the values at the condition. -/
theorem flatMap_ite_eq_filterMap {α β : Type} (c : α → Bool) (f : α → β) :
    ∀ l : List α, (l.flatMap fun t => if c t then [f t] else []) = l.filterMap fun t => if c t then some (f t) else none
  | [] => rfl
  | t :: l => by
      rw [List.flatMap_cons, List.filterMap_cons, flatMap_ite_eq_filterMap c f l]
      cases c t <;> rfl

end Facts0

/-! ## At the route -/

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

/-- **The recipe words of an owner at the route** (Lemma 14.23: every stored word has an immutable address): at the
respelled terminal state, in the decorated replay of the route, every recipe word of an owner has one segment per
letter and is the word of the decorated program at its address. -/
theorem recipeWords_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {v : ℕ} {r : Recipe} (hr : (vertexAt (respellState p) v).1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length ∧
      portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) a, false) =
        (respellState p).1.1.word a := by
  have hF := (baseFacts_route X hT hprobes typed hlabels hLC).segs
  have hv := vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)
  refine ⟨?_, words_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (recipeAddrs_of_owner hv hr ha)⟩
  have h := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hF hv hr ha
  exact (congrArg List.length h).trans (by rw [List.length_map, Expr.length_posWord])

/-- **The keys of the inputs at the route** (Lemmas 14.34 and 14.37): at the respelled terminal
state, with the facts of the
segments at the owners, the keys of the tracking elimination whose origins have a segment at the input are the keys of
the inputs of the decorated replay. -/
theorem insKeys_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hpos : ∀ a, 0 < (RD).readerCount a) (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
    (hRP : ∀ a, railP.run a = routeRail X a) (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = LO l)
    {xt : List ((ℕ × (Word × Word)) × List (ReadSeg (RD)))} {bw K : ℕ} {wct iwt : List (ℕ × ℕ)}
    (hfacts : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (respellState p) xt bw K wct iwt r) :
    ((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.flatMap
        fun t => if (inputSegOfC (R := RD) railP.run (respellState p) listOneP.run TL wct iwt t.2).isSome then [t.1]
          else []) =
      (inputsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).map
        Prod.fst := by
  have hR : railP.run = routeRail X := funext hRP
  have hL' : listOneP.run = LO := funext hL
  have hpr := (startsFacts_route X hT hprobes typed hlabels hLC).off
  rw [hR, hL', map_fst_inputsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p),
    flatMap_ite_eq_filterMap]
  refine List.filterMap_congr rfl fun t _ => ?_
  rw [inputOrigin_eq_isSome (R := RD) (routeTableSide X).NT (routeDeco X p) TL (routeRail X) (respellState p) t.2,
    inputSegOf_eqC (routeRail_dual X) hpr (fun _ => rfl) hfacts t.2]

end Route

end CutGraph

end SymPlGH.Record.Direct
