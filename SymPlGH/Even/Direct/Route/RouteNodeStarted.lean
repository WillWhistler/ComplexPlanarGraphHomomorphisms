module

public import SymPlGH.Even.Direct.ResetReadsProgram
public import SymPlGH.Even.Direct.Route.RoutePositionsBuild
public import SymPlGH.Even.Direct.TrackRunsRoute
public import SymPlGH.Even.Direct.LegsRoute
public import SymPlGH.Even.Direct.Route.RouteFreshPrograms
public import SymPlGH.Even.Direct.TerminalRespell

/-!
# The labels the nodes of the route start, the reset reads and the reset starts as programs

Section 14 (the read of a label that a node starts continues its strand),
Section 14 (the decorated word program has polynomial size and is computed in polynomial time) and Lemma 14.37.

The decorated replay of the route is by definition the decorated replay of the terminal datum of the respelled state
(`routeDeco_eq_termDeco`), so its nodes start the labels the nodes of the terminal datum start. At the respelled
terminal state of the route the tables have their shaped kinds (`tableShapes_route`), so the labels the nodes start are
listed from the free legs with representatives giving their starts (`nodeStartedLabels_route`). The flags of the
tables at an index are programs at the route (`headFreshAtP_fresh`, `lastInAtP_in`), and so are:

* the labels the nodes start, on the input of the starts program (`nsRouteProgram`, `nsRouteP_route`);
* the reset positions of the ports (`rsRouteP`, `rsRouteP_route`);
* the representative starts whose labels no node starts (`stsRouteP`, `stsRouteP_route`).

Each is given a program of the free legs listing exactly the free legs, with representatives giving their starts; the
program of the free legs of the route does (`StrandProg.legsRP_route`, `legsRP_rep_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB PB sSB NodeTablePrograms)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The flags of the tables of the route at an index -/

section Flags

variable {L : ExactFieldPresentation} [StarRing L.K]

/-- **The flags of the fresh outputs of the route at an index are a program** (Lemma 14.34): the
first output, at a label
whose first output is read. -/
theorem headFreshAtP_fresh (T : ReplayTable L.K) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (l m m' j : ℕ) :
    (headFreshAtProgram (routeHeadLabels T transportLabel coreOf)).run (l, ((m, m'), j)) =
      (routeFreshFlags transportLabel coreOf (routeChartL T) l m m').getD j false := by
  rw [headFreshAtProgram_run, routeFreshFlags_eq, headFresh_route]
  by_cases hj : j < m'
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp [hj]
  · rw [List.getD_eq_default _ _ (by simpa using hj)]
    simp [hj]

end Flags

/-- **The flags of the read inputs of the route at an index are a program** (Lemma 14.24): the last input of a
transport. -/
theorem lastInAtP_in (transportLabel l m m' j : ℕ) :
    (lastInAtProgram transportLabel).run (l, ((m, m'), j)) = (routeInFlags transportLabel l m m').getD j false := by
  rw [lastInAtProgram_run]
  unfold routeInFlags
  by_cases hl : l = transportLabel
  · subst hl
    simp only [↓reduceIte, decide_true, Bool.true_and]
    by_cases hj : j < m
    · rw [List.getD_eq_getElem _ _ (by simpa using hj)]
      simp
    · rw [List.getD_eq_default _ _ (by simpa using hj)]
      simp only [decide_eq_false_iff_not]
      omega
  · simp [hl]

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

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- An island core label of the route is of list `1` and is not the transport label. -/
theorem listOne_of_routeCoreOf {l : ℕ} {k : CoreKind} (h : CO l = some k) : LO l = true ∧ l ≠ TL := by
  refine ⟨?_, fun e => ?_⟩
  · have hm : l ∈ routeCoreListOne TT TL (TT).islandLabel :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(l, k), coreKindAt_mem h, rfl⟩)
    exact decide_eq_true hm
  · obtain ⟨s, hs⟩ := mem_islandLabels_of_routeCoreOf TT h
    exact (TT).transportLabel_not_mem_islandLabels s (e ▸ hs)

/-- **The tables of the respelled terminal state of the route have their shaped kinds** (Lemma 14.37): the transport
and the island strips and enlarged leaves are of list `1`. -/
theorem tableShapes_route {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X)) :
    TableShapes LO TS TL CO (routeStripL X) (respellState p) :=
  tableShapes_respell TT (routeTypes TT (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) LO TS hT.wellFormed.recipes typed.2.2.2
    (routeCoreNodup X (routeTyping X)) rfl
    (decide_eq_true (by simp [routeCoreListOne, routeListOne] : TL ∈ routeCoreListOne TT TL (TT).islandLabel))
    (fun l h => by
      obtain ⟨s, hs⟩ := routeStripL_sl X l h
      exact ⟨(listOne_of_routeCoreOf X hs).1, (listOne_of_routeCoreOf X hs).2, s, hs⟩)
    (fun _ _ h => listOne_of_routeCoreOf X h)

/-- **The labels the nodes of the route start are listed from the free legs** (Lemma 14.34): at the respelled
terminal state, with the free legs listed with representatives giving their starts, a label carried by a letter of the
drawing is listed exactly when a node of the decorated replay of the route starts it. -/
theorem nodeStartedLabels_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {legsR : List (CEnd × StartRep)}
    (hlegs : ∀ s, s ∈ legsR.map Prod.fst ↔ LegStart LO TS (routeRail X) (respellState p) s)
    (hrep : ∀ sr ∈ legsR, repStart (respellState p) sr.2 = (endLetter (routeDeco X p) (respellState p) sr.1).2.1)
    {x lab : StrandStart} (hx : positionLabel (respellState p) x = some lab) :
    lab ∈ nodeStartedLabels (routeTableSide X).NT (respellState p) legsR ↔
      (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  exact mem_nodeStartedLabels_terminal hB.segs (startsFacts_route X hT hprobes typed hlabels hLC) hlegs hrep
    hB.coupons (tableShapes_route X hT typed) hx

/-- **The program of the labels the nodes of the route start**, at the flags of the route and the bound of its coupon
nodes. -/
def nodeStartedRouteProgram {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) :
    Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
      (listBitEncoding sSB) :=
  nodeStartedProgram P (headFreshAtProgram (routeHeadLabels TT TL CO)) (lastInAtProgram TL) (couponBound X)

/-- **The program of the labels the nodes of the route start computes them** at the respelled terminal state. -/
theorem nodeStartedRouteProgram_run {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X))
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b) (legsR : List (CEnd × StartRep)) :
    (nodeStartedRouteProgram X P).run (respellState p, legsR) =
      nodeStartedLabels (routeTableSide X).NT (respellState p) legsR := by
  have hC := couponFacts_route X hT typed
  exact nodeStartedProgram_run P hb _ _ (fun l m m' j => by rw [hC.fresh]; exact headFreshAtP_fresh TT TL CO l m m' j)
    (fun l m m' j => by rw [hC.inFlagsEq]; exact lastInAtP_in TL l m m' j) (portLen_coupon_route X hT typed) legsR

/-- **The program of the labels the nodes of the route start on the input of the starts program**, input
`(state, (cuts, legs))`. -/
def nsRouteProgram {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) :
    Program StIn (List StrandStart) stInB (listBitEncoding sSB) :=
  let s : Program StIn MacroState stInB macroStateBits := projectFirst _ _
  let legs : Program StIn (List (CEnd × StartRep)) stInB cERLB := (projectSecond _ _).comp (projectSecond _ _)
  (nodeStartedRouteProgram X P).comp (s.fanout legs)

/-- **The labels the nodes of the route start, by the program on the input of the starts program**
(Lemma 14.34): with free legs listed with representatives giving their starts, the program lists,
among the labels of the
drawing, exactly the labels a node of the decorated replay of the route starts. -/
theorem nsRouteP_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b) (cutsR : List ((ℕ × ℕ) × StartRep))
    {legsR : List (CEnd × StartRep)}
    (hlegs : ∀ s, s ∈ legsR.map Prod.fst ↔ LegStart LO TS (routeRail X) (respellState p) s)
    (hrep : ∀ sr ∈ legsR, repStart (respellState p) sr.2 = (endLetter (routeDeco X p) (respellState p) sr.1).2.1) :
    ∀ x lab, positionLabel (respellState p) x = some lab →
      (lab ∈ (nsRouteProgram X P).run (respellState p, (cutsR, legsR)) ↔
        (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab) := by
  intro x lab hx
  simp only [nsRouteProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [nodeStartedRouteProgram_run X hT typed P hb legsR]
  exact nodeStartedLabels_route X hT hprobes typed hlabels hLC hlegs hrep hx

/-- **The program of the reset positions of the ports of the route** (Lemma 14.34), from a program of the
free legs. -/
def rsRouteP {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b)
    (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB) :
    Program MacroState (List (List (List (ℕ × ℕ)))) macroStateBits
      (listBitEncoding (listBitEncoding (listBitEncoding (prodBitEncoding NB NB)))) :=
  resetsProgram ((nodeStartedRouteProgram X P).comp ((Program.identity macroStateBits).fanout legsRP))

/-- **The program of the reset positions of the route computes them** (Lemma 14.34): at the respelled
terminal state, with a program of the free legs listing exactly the free legs with representatives giving their
starts, the read lists of the program are the reset positions of the ports of the decorated replay of the route. -/
theorem rsRouteP_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
    (hlegs : ∀ s, s ∈ (legsRP.run (respellState p)).map Prod.fst ↔ LegStart LO TS (routeRail X) (respellState p) s)
    (hrep : ∀ sr ∈ legsRP.run (respellState p),
      repStart (respellState p) sr.2 = (endLetter (routeDeco X p) (respellState p) sr.1).2.1) :
    ∀ v < (respellState p).1.2.2.length, ∀ k < (vertexAt (respellState p) v).2.length,
      rdOf ((rsRouteP X P legsRP).run (respellState p)) v k =
        portResetsOf (routeTableSide X).NT (routeDeco X p) (respellState p) v k := by
  intro v hv k hk
  unfold rsRouteP
  refine rdOf_resetsProgram _ (fun x lab hx => ?_) hv hk
  simp only [Program.comp_run, Program.fanout_run, Program.identity_run]
  rw [nodeStartedRouteProgram_run X hT typed P hb]
  exact nodeStartedLabels_route X hT hprobes typed hlabels hLC hlegs hrep hx

/-- **The program of the representative starts of the route whose labels no node starts** (Lemma 14.34),
input `(bound, state)`, from a program of the free legs. -/
def stsRouteP {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b)
    (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB) :
    Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB) :=
  let s : Program (List Unit × MacroState) MacroState circleInB macroStateBits := projectSecond _ _
  (resetStartsProgram P (headFreshAtProgram (routeHeadLabels TT TL CO)) (lastInAtProgram TL) (couponBound X)).comp
    (s.fanout (legsRP.comp s))

/-- **The program of the reset starts of the route computes them** (Lemma 14.34): at the respelled terminal
state, with a program of the free legs listing exactly the free legs with representatives giving their starts, the
program outputs the representative starts whose labels no node of the decorated replay of the route starts. -/
theorem stsRouteP_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
    (hlegs : ∀ s, s ∈ (legsRP.run (respellState p)).map Prod.fst ↔ LegStart LO TS (routeRail X) (respellState p) s)
    (hrep : ∀ sr ∈ legsRP.run (respellState p),
      repStart (respellState p) sr.2 = (endLetter (routeDeco X p) (respellState p) sr.1).2.1) (B : List Unit) :
    (stsRouteP X P legsRP).run (B, respellState p) =
      resetLabelStarts (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p) := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hC := couponFacts_route X hT typed
  simp only [stsRouteP, Program.comp_run, Program.fanout_run, projectSecond_run]
  rw [resetStartsProgram_run P hb _ _ (fun l m m' j => by rw [hC.fresh]; exact headFreshAtP_fresh TT TL CO l m m' j)
    (fun l m m' j => by rw [hC.inFlagsEq]; exact lastInAtP_in TL l m m' j) (portLen_coupon_route X hT typed),
    resetStarts_eq hB.segs (startsFacts_route X hT hprobes typed hlabels hLC) hlegs hrep hB.coupons
      (tableShapes_route X hT typed)]
  rfl

/-- **The representatives of the free legs of the route give their starts** (Lemma 14.34): at every leg listed by the
program of the free legs of the route, the start of its representative is the start of the leg in the decorated
replay of the route. -/
theorem legsRP_rep_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
      (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB)
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
    (hL : ∀ l, listOneP.run l = LO l) (TP : TablePieces LO TS)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hr_p : ∀ a, railP.run a = routeRail X a) :
    ∀ sr ∈ (StrandProg.legsRP piecesP listOneP (StrandProg.routeArgProgram X listOneP) railP (legWindow X) TL).run
        (respellState p),
      repStart (respellState p) sr.2 = (endLetter (routeDeco X p) (respellState p) sr.1).2.1 := fun sr hsr =>
  congrArg Prod.snd ((StrandProg.legsRP_route piecesP listOneP railP X hT hprobes typed hlabels hLC hL TP hP hr_p).2 sr
    hsr).2

end Route

end CutGraph

end SymPlGH.Record.Direct
