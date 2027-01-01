module

public import SymPlGH.Even.Direct.TrackKeysProgram
public import SymPlGH.Even.Direct.Cut.CutLeafTable
public import SymPlGH.Even.Direct.DerivedExprTablesProgram
public import SymPlGH.Even.Direct.TrackNodesProgram
public import SymPlGH.Even.Direct.CircleCutsProgram
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase

/-!
# The tables of the tracked nodes of the decorated replay as a program

See Section 14. The tables of
the tracked nodes (`TrackNodeTables`) are computed from the state and a bound on the cuts of its circles
(`trackTablesProgram`): the tables of the expressions of the decorated replay from the state and the cuts of the circles
inside the owners (`tbExprProgram`, `derivedExprTablesProgram`), and the keys of the oracle values of the nodes from the
state, the table of the word nodes of the leaves and the table of the word nodes of the readers of their read inputs,
read off these tables (`tbKeysProgram`, `leafTabP`, `iwTabProgram`, `keysOfProgram`); the carried positions and their members are given
by programs of their own. At the route the tables agree with the decorated replay (`trackTablesP_route`): the
expressions and the nodes always, the keys when the facts of the tables at the leaves of the owners hold
(`KeySegFacts`), the carried positions and their members when their programs compute them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB PLB UB MSB NodeTablePrograms)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits TNTupleT tnTupleBits ExprTables exprTablesBits
  derivedExprTables derivedExprTablesProgram derivedExprTablesProgram_run derivedExprTables_of
  derivedExprTables_vertexOK NodeWindowPrograms)

namespace CutGraph

/-! ## The program -/

section Program

/-- **The tables of the tracked nodes from their fields**, as a program. -/
def tnOfTupleProgram {I : Type} {eI : BitEncoding I} (t : Program I TNTupleT eI tnTupleBits) :
    Program I TrackNodeTables eI trackNodeTablesBits :=
  Program.ofEncodedWord trackNodeTablesBits ((encodeAsBits tnTupleBits).comp t)
    (fun i => ⟨(t.run i).1, (t.run i).2.1, (t.run i).2.2.1, (t.run i).2.2.2⟩) fun _ => rfl

/-- Running the program `tnOfTupleProgram t` on `i` returns `⟨(t.run i).1, (t.run i).2.1, (t.run i).2.2.1,
(t.run i).2.2.2⟩`. -/
@[simp] theorem tnOfTupleProgram_run {I : Type} {eI : BitEncoding I} (t : Program I TNTupleT eI tnTupleBits) (i : I) :
    (tnOfTupleProgram t).run i = ⟨(t.run i).1, (t.run i).2.1, (t.run i).2.2.1, (t.run i).2.2.2⟩ := rfl

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I) (b : ℕ)

/-- **The tables of the expressions of the decorated replay**, input `(B, p)`: from the state and the cuts of the
circles inside the owners below twice the bound `B`. -/
def tbExprProgram : Program (List Unit × MacroState) ExprTables circleInB exprTablesBits :=
  (derivedExprTablesProgram b).comp ((projectSecond UB MSB).fanout (circleCutsProgram O))

/-- **The program of the tables of the expressions computes them** for a recipe datum whose cuts are the cuts of the
circles inside the owners, when the starts of the state are replayed by its history, the owners are typed for their
circles, the rails are closed under the dual and the state has at most as many cuts as the bound. -/
theorem tbExprProgram_run (hrail : ∀ a, rail (dualLetter a) = rail a) {B : List Unit} {p : MacroState}
    (hist : p.StartsHistory) (hp : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc rail p).length ≤ B.length) (dd : MacroState → RecipeDatum)
    (hdd : (dd p).cuts = circleCuts listOne tsrc rail p) :
    (tbExprProgram O b).run (B, p) = derivedExprTables dd b p := by
  have hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p := fun s hs => by
    rw [hdd] at hs
    obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hs
    obtain ⟨r, hr, ha⟩ := address_of_mem_nodeCircleCuts listOne tsrc rail hx
    exact recipeAddrs_of_owner hv hr ha
  simp only [tbExprProgram, Program.comp_run, Program.fanout_run, projectSecond_run]
  rw [circleCutsProgram_run O hrail hp hB, ← hdd, derivedExprTablesProgram_run dd b p hist hcuts]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

/-- **The keys of the oracle values of the nodes**, input `(B, p)`: from the state, the table of the word nodes of the
leaves and the table of the word nodes of the readers of their read inputs, read off the tables of the expressions. -/
def tbKeysProgram : Program (List Unit × MacroState) (List (List ℕ)) circleInB (listBitEncoding LNB) :=
  let st : Program _ MacroState circleInB macroStateBits := projectSecond UB MSB
  let lt : Program _ LTIn circleInB lTInB := st.fanout (tbExprProgram O b)
  (keysOfProgram railP listOneP kdP tl xt bw K).comp (st.fanout (((projectSecond _ PLB).comp ((leafTabP P Q).comp lt)).fanout
    ((iwTabProgram Q).comp lt)))

/-- Running the table keys program returns the keys of the table expressions. -/
theorem tbKeysProgram_run (B : List Unit) (p : MacroState) :
    (tbKeysProgram O b P Q railP listOneP kdP tl xt bw K).run (B, p) =
      (keysOfProgram railP listOneP kdP tl xt bw K).run (p, (wcTabW NT b ((tbExprProgram O b).run (B, p)) p,
        iwTabW NT ((tbExprProgram O b).run (B, p)) p)) := by
  simp only [tbKeysProgram, Program.comp_run, Program.fanout_run, projectSecond_run, leafTabProgram_run, iwTabProgram_run]

/-- **The tables of the tracked nodes as a program**, input `(B, p)`: the tables of the expressions, the keys, and the
carried positions and their members computed by `carriedP` and `readsP`. -/
def trackTablesProgram
    (carriedP : Program (List Unit × MacroState) (List (List ((ℕ × ℕ × Bool) × ℕ))) circleInB
      (listBitEncoding (listBitEncoding (prodBitEncoding cellBits NB))))
    (readsP : Program (List Unit × MacroState) (List (List MemberRead)) circleInB
      (listBitEncoding (listBitEncoding memberReadBits))) :
    Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits :=
  tnOfTupleProgram ((tbExprProgram O b).fanout ((tbKeysProgram O b P Q railP listOneP kdP tl xt bw K).fanout (carriedP.fanout readsP)))

/-- Running the tracking tables program returns the tracking tables. -/
theorem trackTablesProgram_run
    (carriedP : Program (List Unit × MacroState) (List (List ((ℕ × ℕ × Bool) × ℕ))) circleInB
      (listBitEncoding (listBitEncoding (prodBitEncoding cellBits NB))))
    (readsP : Program (List Unit × MacroState) (List (List MemberRead)) circleInB
      (listBitEncoding (listBitEncoding memberReadBits))) (B : List Unit) (p : MacroState) :
    (trackTablesProgram O b P Q railP listOneP kdP tl xt bw K carriedP readsP).run (B, p) =
      ⟨(tbExprProgram O b).run (B, p), (tbKeysProgram O b P Q railP listOneP kdP tl xt bw K).run (B, p), carriedP.run (B, p),
        readsP.run (B, p)⟩ := by
  simp only [trackTablesProgram, tnOfTupleProgram_run, Program.fanout_run]

end Program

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

/-- **The program of the tables of the tracked nodes at the route** (Lemmas 14.34 and 14.37): at a terminal state of
the
route under the hypotheses of `routeDeco_laws`, with a bound covering the cuts of the circles of the respelled state,
the programs of the rails, of the labels of list `1` and of the kinds of the cores of the route, the facts of the
tables at the leaves of every owner (`KeySegFacts`, at the table of the word nodes read off the computed tables), and
programs computing the carried positions and their members of the nodes, the output agrees with the decorated replay
of the route at the respelled state. -/
theorem trackTablesP_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (Q : NodeWindowPrograms (routeTableSide X).NT b)
    {I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)}
    (O : OrbitIdPrograms I)
    (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hRP : ∀ a, railP.run a = routeRail X a)
    (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = (routeTableSide X).NT.listOne l)
    (kdP : Program ℕ ℕ NB NB)
    (hkd : ∀ l, kdP.run l = coreKindCode (routeCoreOf (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel l))
    (xt : List ((ℕ × (Word × Word)) × List (ReadSeg ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))))) (bw K : ℕ)
    (carriedP : Program (List Unit × MacroState) (List (List ((ℕ × ℕ × Bool) × ℕ))) circleInB
      (listBitEncoding (listBitEncoding (prodBitEncoding cellBits NB))))
    (readsP : Program (List Unit × MacroState) (List (List MemberRead)) circleInB
      (listBitEncoding (listBitEncoding memberReadBits)))
    (B : List Unit)
    (hB : (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
        (respellState p)).length ≤ B.length)
    (hF : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p) xt bw K
        (wcTabW (routeTableSide X).NT b (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p))
        (iwTabW (routeTableSide X).NT (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p)) r)
    (hcarried : carriedP.run (B, respellState p) = (List.range (respellState p).1.2.2.length).map fun v =>
      (decoCarriedOf ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) (respellState p) (vertexAt (respellState p) v)).map Prod.snd)
    (hreads : readsP.run (B, respellState p) = (List.range (respellState p).1.2.2.length).map fun v =>
      nodeCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) v) :
    ((trackTablesProgram O b P Q railP listOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw K carriedP
        readsP).run (B, respellState p)).Of
      ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) b
      (respellState p) := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hexpr : (tbExprProgram O b).run (B, respellState p) =
      derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p) :=
    tbExprProgram_run O b (routeRail_dual X) hB0.segs.history (circleTyped_of_segFacts hB0.segs hB0.once) hB
      (fun _ => routeRecipeDatum X p) rfl
  have hrun := trackTablesProgram_run O b P Q railP listOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw K
    carriedP readsP B (respellState p)
  have he := (congrArg TrackNodeTables.expr hrun).trans hexpr
  have hk : ((trackTablesProgram O b P Q railP listOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw K carriedP
      readsP).run (B, respellState p)).keys = (keysOfProgram railP listOneP kdP (routeTable X (routeTyping X)).transportLabel
        xt bw K).run (respellState p, (wcTabW (routeTableSide X).NT b
          (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p)) (respellState p),
          iwTabW (routeTableSide X).NT (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
            (respellState p))) :=
    (congrArg TrackNodeTables.keys hrun).trans ((tbKeysProgram_run O b P Q railP listOneP kdP _ xt bw K B
      (respellState p)).trans (congrArg (fun et => (keysOfProgram railP listOneP kdP
        (routeTable X (routeTyping X)).transportLabel xt bw K).run
          (respellState p, (wcTabW (routeTableSide X).NT b et (respellState p),
            iwTabW (routeTableSide X).NT et (respellState p)))) hexpr))
  refine ⟨?_, fun v hv => ?_, hk.trans (keysOfP_run_of railP listOneP kdP _ xt bw K hRP (routeRail_dual X)
    hB0.segs.nodup hL hkd hF), (congrArg TrackNodeTables.carried hrun).trans hcarried,
    (congrArg TrackNodeTables.reads hrun).trans hreads⟩
  · rw [he]
    exact derivedExprTables_of (routeTableSide X).NT _ b (respellState p)
  · rw [he]
    exact derivedExprTables_vertexOK (routeTableSide X).NT _ b (respellState p) (vertexAt_mem _ hv)

end Route

end CutGraph

end SymPlGH.Record.Direct
