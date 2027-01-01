module

public import SymPlGH.Even.Direct.TrackTablesProgram
public import SymPlGH.Even.Direct.TrackRunsRoute
public import SymPlGH.Even.Direct.TrackElimErase
public import SymPlGH.Even.Direct.TrackElimProgram
public import SymPlGH.Even.Direct.Cut.CutGraphInit

/-!
# The compiled expression of the decorated replay as a program

See Section 14. The tracking elimination and the oracle of the decorated
replay are projections of one combined run (`runC`), along which the expressions of the oracle node and of the tracked
node of every combined node agree (`exprAgreeC_eliminateC`); so the expression of the tracking elimination is the
compiled expression of the decorated replay (`finalKt_fst`). The elimination on tables moves the expressions without
reading the carried positions or the runs (`expr_closeNodesKtT_eliminateKtT`), so the compiled expression is computed
by the program of the tracking elimination on the tables of the tracking elimination and of the tracked nodes, with any
carried positions (`exprP`, `exprP_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB PLB PB UB MSB sSB NodeTablePrograms)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits trackNodesT trackNodesT_eq trackNodesProgram
  trackNodesProgram_run ExprTables derivedExprTables derivedExprTables_of derivedExprTables_vertexOK
  NodeWindowPrograms)

namespace CutGraph

/-! ## The expressions of the two runs agree -/

section Agree

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The expression of closing tracked nodes is closing their expressions. -/
theorem closeNodesKt_fst (e0 : ℕ) : ∀ nodes : List (List (ℕ × Bool) × NodeKt R),
    (closeNodesKt e0 nodes).1 = closeNodes e0 (nodes.map (mapSnd Prod.fst))
  | [] => rfl
  | x :: rest => by
      simp only [closeNodesKt, tensorKt, List.map_cons, closeNodes, closeNodesKt_fst e0 rest]

/-- **The expressions of the oracle node and of the tracked node of every combined node agree.** -/
def ExprAgreeC (nodes : List (List (ℕ × Bool) × NodeC R)) : Prop := ∀ n ∈ nodes, n.2.2.2.1 = n.2.1.1

variable (Dd : ReplayDeco) (p : MacroState) (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) (e0 : ℕ)
  (addr : ℕ → ℕ)

/-- An elimination step keeps the expression agreement. -/
theorem exprAgreeC_elimStepC {NT : NodeTables R.signature} {nodes : List (List (ℕ × Bool) × NodeC R)}
    (h : ExprAgreeC nodes) :
    ExprAgreeC (elimStepC NT Dd p segs ent e0 addr nodes) := by
  unfold elimStepC
  rcases hf : fuseSplit nodes with _ | ⟨⟨e, b⟩, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨⟨e, b⟩, x, rest⟩
    · exact h
    · obtain ⟨hperm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact expr_capLoopC e0 addr NT Dd p segs ent e b (h x (hperm.symm.subset List.mem_cons_self))
      · exact h n (hperm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨hperm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact expr_fuseC e0 addr NT Dd p segs ent e b (h x (hperm.symm.subset List.mem_cons_self))
        (h y (hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h n (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- The elimination keeps the expression agreement. -/
theorem exprAgreeC_eliminateC {NT : NodeTables R.signature} :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeC R)), ExprAgreeC nodes →
    ExprAgreeC (eliminateC NT Dd p segs ent e0 addr k nodes)
  | 0, _, h => h
  | k + 1, _, h => exprAgreeC_eliminateC k _ (exprAgreeC_elimStepC Dd p segs ent e0 addr h)

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (rail : Letter → Bool)

/-- The initial nodes satisfy the expression agreement. -/
theorem exprAgreeC_initC : ExprAgreeC (initC X NT T Dd hpos transportLabel coreOf rail p) := by
  intro n hn
  obtain ⟨j, -, b, -, h2, h3⟩ := mem_initFrom X NT T Dd hpos transportLabel coreOf rail p 0 0 p.1.2.2 n hn
  rw [h2, h3]
  rfl

/-- **The expression of the tracking elimination is the compiled expression of the oracle of the decorated replay.** -/
theorem finalKt_fst :
    (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 =
      (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).1 := by
  rw [finalKt_eq, decoFinalW_eq, closeNodesKt_fst, closeNodesW_fst, List.map_map, List.map_map]
  congr 1
  have h := exprAgreeC_eliminateC (NT := NT) Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
    p.1.ribbonNames.length _ (exprAgreeC_initC Dd p X NT T hpos transportLabel coreOf rail)
  refine List.map_congr_left fun n hn => ?_
  simp only [Function.comp_apply, mapSnd]
  rw [h n hn]

end Agree

/-! ## The elimination on tables moves the expressions alone -/

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L} {tt tt' : TrackTables} (he : tt'.e0 = tt.e0)
  (ha : tt'.addr = tt.addr)

include he ha in
/-- **The expression of the elimination on tables reads neither the carried positions nor the runs.** -/
theorem expr_closeNodesKtT_eliminateKtT (hs : tt'.steps = tt.steps) (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    (closeNodesKtT tt (eliminateKtT tt nodes)).1 =
      (closeNodesKtT tt' (eliminateKtT tt' (nodes.map (mapSnd eraseCarried)))).1 := by
  unfold closeNodesKtT eliminateKtT
  rw [hs, he, ← eliminateKtTN_eraseCarried he ha, ← closeNodesKt_eraseCarried]
  rfl

end Tables

/-! ## The tracked nodes at any carried positions -/

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {b : ℕ} (P : NodeTablePrograms NT b)
  (hb : 1 ≤ b) (Q : NodeWindowPrograms NT b) {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {p : MacroState}

include P hb in
/-- **The tracked nodes at tables agreeing on the expressions and the keys** are those of the state, but for their
carried positions. -/
theorem trackNodesT_erase {tb : TrackNodeTables} (hexpr : tb.expr.Of b Dd p)
    (hverts : ∀ v < p.1.2.2.length, tb.expr.VertexOK b Dd p (vertexAt p v))
    (hkeys : tb.keys = (List.range p.1.2.2.length).map fun v =>
      (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst) :
    (trackNodesT X NT Q p tb).map (mapSnd eraseCarried) =
      (trackNodes X NT T Dd hpos transportLabel coreOf rail p).map (mapSnd eraseCarried) := by
  set tb' : TrackNodeTables := ⟨tb.expr, tb.keys,
    (List.range p.1.2.2.length).map fun v => (decoCarriedOf X NT T Dd p (vertexAt p v)).map Prod.snd,
    (List.range p.1.2.2.length).map fun v => nodeCarriedReads NT Dd p v⟩ with htb'
  have h' : tb'.Of X NT T Dd hpos transportLabel coreOf rail b p := ⟨hexpr, hverts, hkeys, rfl, rfl⟩
  rw [← trackNodesT_eq P hb Q h']
  unfold trackNodesT
  rw [List.map_map, List.map_map]
  rfl

end Nodes

/-! ## The program -/

section Program

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I) (b : ℕ) (P : NodeTablePrograms NT b)
  (Q : NodeWindowPrograms NT b) (Xc : CompressedExpansion R.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (hletter : ∀ x, letterP.run x = (Xc.letterOf x).val)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB))

/-- **The compiled expression as a program**, input `(B, p)`: the expression of the tracking elimination on the tables
of the tracking elimination and of the tracked nodes, the tracked nodes without carried positions. -/
def exprP : Program (List Unit × MacroState) (CExpr R.signature) circleInB (compressBits (S := R.signature)) :=
  let st : Program _ MacroState circleInB macroStateBits := projectSecond UB MSB
  let tb := trackTablesProgram O b P Q railP listOneP kdP tl xt bw K (constant _ _ []) (constant _ _ [])
  (projectFirst _ _).comp ((trackElimProgram R).comp ((tracksProgram O stsP).fanout
    ((trackNodesProgram P Q Xc letterP hletter).comp (st.fanout tb))))

/-- Running the expression program returns the closed eliminated tracked nodes. -/
theorem exprProgram_run (B : List Unit) (p : MacroState) :
    (exprP O b P Q Xc letterP hletter railP listOneP kdP tl xt bw K stsP).run (B, p) =
      (closeNodesKtT ((tracksProgram O stsP).run (B, p)) (eliminateKtT ((tracksProgram O stsP).run (B, p))
        (trackNodesT Xc NT Q p ((trackTablesProgram O b P Q railP listOneP kdP tl xt bw K (constant _ _ [])
          (constant _ _ [])).run (B, p))))).1 := by
  simp only [exprP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    trackElimProgram_run, trackNodesProgram_run]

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

/-- **The program of the compiled expression at the route** (Lemmas 14.34 and 14.37): at a terminal
state of the route under
the hypotheses of `routeDeco_laws`, with a bound covering the cuts of the circles of the respelled state, a program of
the representative starts, the programs of the rails, of the labels of list `1` and of the kinds of the cores of the
route, and the facts of the tables at the leaves of every owner (`KeySegFacts`), the output is the compiled expression
of the oracle of the decorated replay of the route at the respelled state. -/
theorem exprP_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : NodeWindowPrograms (routeTableSide X).NT b) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (hletter : ∀ x, letterP.run x = (((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table).letterOf x).val)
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
    (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB))
    (B : List Unit)
    (hB : (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
        (respellState p)).length ≤ B.length)
    (hS : stsP.run (B, respellState p) =
      resetLabelStarts (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p))
    (hF : ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (respellState p) xt bw K
        (wcTabW (routeTableSide X).NT b (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p))
        (iwTabW (routeTableSide X).NT (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p)) r) :
    (exprP O b P Q ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) letterP hletter railP listOneP
        kdP (routeTable X (routeTyping X)).transportLabel xt bw K stsP).run (B, respellState p) =
      (decoFinalW ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
        (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).1 := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have htt := tracksP_route X hT hprobes typed hlabels hLC O stsP B hB hS
  have hexpr : (tbExprProgram O b).run (B, respellState p) =
      derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p) :=
    tbExprProgram_run O b (routeRail_dual X) hB0.segs.history (circleTyped_of_segFacts hB0.segs hB0.once) hB
      (fun _ => routeRecipeDatum X p) rfl
  have hrun := trackTablesProgram_run O b P Q railP listOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw K
    (constant _ _ []) (constant _ _ []) B (respellState p)
  have he := (congrArg TrackNodeTables.expr hrun).trans hexpr
  have hk := (congrArg TrackNodeTables.keys hrun).trans ((tbKeysProgram_run O b P Q railP listOneP kdP
    (routeTable X (routeTyping X)).transportLabel xt bw K B (respellState p)).trans
      ((congrArg (fun et => (keysOfProgram railP listOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw K).run
        (respellState p, (wcTabW (routeTableSide X).NT b et (respellState p),
          iwTabW (routeTableSide X).NT et (respellState p)))) hexpr).trans
      (keysOfP_run_of railP listOneP kdP _ xt bw K hRP (routeRail_dual X) hB0.segs.nodup hL hkd hF)))
  set tb := (trackTablesProgram O b P Q railP listOneP kdP (routeTable X (routeTyping X)).transportLabel xt bw K
    (constant _ _ []) (constant _ _ [])).run (B, respellState p) with htbdef
  have hOf : tb.expr.Of b (routeDeco X p) (respellState p) := by
    rw [he]
    exact derivedExprTables_of (routeTableSide X).NT _ b (respellState p)
  have hV : ∀ v < (respellState p).1.2.2.length,
      tb.expr.VertexOK b (routeDeco X p) (respellState p) (vertexAt (respellState p) v) := fun v hv => by
    rw [he]
    exact derivedExprTables_vertexOK (routeTableSide X).NT _ b (respellState p) (vertexAt_mem _ hv)
  have hErase := trackNodesT_erase P hb Q (T := routeTable X (routeTyping X)) (Dd := routeDeco X p)
    (hpos := hpos) (transportLabel := (routeTable X (routeTyping X)).transportLabel)
    (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (rail := routeRail X) (p := respellState p) hOf hV hk
  have s1 := exprProgram_run O b P Q _ letterP hletter railP listOneP kdP (routeTable X (routeTyping X)).transportLabel xt
    bw K stsP B (respellState p)
  have s2 := expr_closeNodesKtT_eliminateKtT (tt := (tracksProgram O stsP).run (B, respellState p))
    (tt' := (tracksProgram O stsP).run (B, respellState p)) rfl rfl rfl
    (trackNodesT ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT Q
      (respellState p) tb)
  have s3 := congrArg (fun nodes => (closeNodesKtT ((tracksProgram O stsP).run (B, respellState p))
    (eliminateKtT ((tracksProgram O stsP).run (B, respellState p)) nodes)).1) hErase
  have s4 := (expr_closeNodesKtT_eliminateKtT (tt := (tracksProgram O stsP).run (B, respellState p))
    (tt' := (tracksProgram O stsP).run (B, respellState p)) rfl rfl rfl
    (trackNodes ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p))).symm
  have s5 := congrArg (fun tt => (closeNodesKtT tt (eliminateKtT tt
    (trackNodes ((routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table) (routeTableSide X).NT
      (routeTable X (routeTyping X)) (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)))).1) htt
  have s6 := (congrArg Prod.fst (finalKt_tracks (routeTableSide X).NT (routeDeco X p) (respellState p)
    ((routeDatumAt X (routeTyping X)).routeExpansion
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
    (routeTable X (routeTyping X)) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X))).symm
  have s7 := finalKt_fst (routeDeco X p) (respellState p) ((routeDatumAt X (routeTyping X)).routeExpansion
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
    (routeTableSide X).NT (routeTable X (routeTyping X)) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

end Route

end CutGraph

end SymPlGH.Record.Direct
