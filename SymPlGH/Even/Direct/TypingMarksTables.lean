module

public import SymPlGH.Even.Direct.TypingMarksRoute
public import SymPlGH.Even.Direct.MarksTrack
public import SymPlGH.Even.Direct.Cut.CutStartsProgram
public import SymPlGH.Even.Direct.TrackNodesProgram
public import SymPlGH.Even.Direct.LabelStarts

/-!
# The typing starts of the route from tables

Lemma 14.34 (the decorated word program has polynomial size and is computed in polynomial time; a start reader is
applied after the stored state, directly on its letter; every strand `τ` of the expansion (Lemma 14.23)
has a chosen start, with a variable `x_τ`).

The typing starts of a vertex are read off a context of tables (`TyCtx`): the vertices of the state, the tables of the
tracked nodes, the free legs at which strands start, the cuts of the circles, the labels the nodes start, the context
of the starts (the replayed program of the starts), the length of the ribbon program and the fresh ribbon
(`vertexMarksT`). The label of a node is read off the replayed program of the starts (`nodeLabelT_eq`), the label of a
read off the label of the place of its start (`readLabelT_eq`), the direction of a port place off the context of the
starts (`couponEndT_eq`). At the context of the respelled terminal state of the route, with the free legs and the
labels the nodes start given by their specifications, these are the typing starts of the vertices
(`vertexMarksT_route`), and the starts of the compiled state are those of its vertices at the variable offsets of the
tracking elimination (`typingMarksT_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Record.Direct.TrackW

/-! ## The context of the tables -/

/-- **The context of the typing starts**: the vertices of the state, the tables of the tracked nodes, the free legs at
which strands start, the cuts of the circles, the labels the nodes start, the context of the starts, the length of the
ribbon program and the fresh ribbon. -/
abbrev TyCtx := List MacroVertex × (TrackNodeTables × (List CEnd × (List (ℕ × ℕ) × (List StrandStart ×
  (SCtx × (ℕ × ℕ))))))

/-- **The label of the node at an address**, read off the replayed program of the starts `ps` below the length `rl`
of the ribbon program, the fresh label of the address above it. -/
def nodeLabelT (ps : DecoProgram) (rl fr a : ℕ) : ℕ × ℕ :=
  if a < rl then
    (if (decoNodeCode (ps.node a)).1 = 1 then ((decoNodeCode (ps.node a)).2.2.1, (decoNodeCode (ps.node a)).2.2.2.1)
      else (0, 0))
  else (fr, a)

/-- **The label of a node read off the replayed program of the starts is the label of the node.** -/
theorem nodeLabelT_eq (p : MacroState) (a : ℕ) :
    nodeLabelT (labelTable p).1 (ribbonProgram p).length (freshRibbon p) a = nodeLabel p a := by
  unfold nodeLabelT nodeLabel
  by_cases h : a < (ribbonProgram p).length
  · simp only [h, ↓reduceIte]
    rw [show realProgram p = (labelTable p).1.map (DecoNode.mapLetter (startLetterAt (startLetter p))) from rfl,
      node_map_mapLetter]
    generalize (labelTable p).1.node a = n
    rcases n with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | i | ⟨g, i⟩ <;> rfl
  · simp only [h, ↓reduceIte]

/-- **The label of a read off the replayed program of the starts**: the label of the place of its start. -/
def readLabelT (ts : TableState) (st : StrandStart × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  (((ts.1.word (CompileProg.tableAddr ts.2 st.1.1))[st.1.2]?).map fun t => t.2.1).getD (0, 0)

/-- Reading a label from the label table is reading the label. -/
theorem readLabelT_eq (p : MacroState) (st : StrandStart × (ℕ × ℕ × ℕ)) :
    readLabelT (labelTable p) st = readLabel p st := by
  unfold readLabelT readLabel
  rw [positionLabel_table]

/-- **The test at a port place of a coupon node read off the context of the starts.** -/
def couponEndT (vs : List MacroVertex) (lo : ℕ → Bool) (sc : SCtx) (v k i : ℕ) : Bool :=
  match (vs.getD v (.inl 0, [])).1 with
  | .inl l => !lo l && portDirT sc.1 ((vs.getD v (.inl 0, [])).2.getD k (0, false)) i
      (portLenT sc ((vs.getD v (.inl 0, [])).2.getD k (0, false)))
  | .inr _ => false

/-- The coupon end from the tables is the coupon end. -/
theorem couponEndT_eq (lo : ℕ → Bool) (p : MacroState) :
    couponEndT p.1.2.2 lo (sCtxOf p) = couponEndB lo p := by
  funext v k i
  simp only [couponEndT, couponEndB, CutGraph.vertexAt, CutGraph.portOf, portLenT_sCtxOf]
  cases (p.1.2.2.getD v (Sum.inl 0, [])).1 with
  | inl l => exact congrArg (fun c => !lo l && c) (portDirT_label p _ i)
  | inr _ => rfl

/-- The strand starts read at a row, from the tables of the expressions. -/
def rowStartsT (et : ExprTables) (row : List (ℕ × Bool)) : List (StrandStart × (ℕ × ℕ × ℕ)) :=
  et.starts.filter fun st => decide (readPort (TrackW.endAt et.ends) st ∈ row)

/-- **The typing starts of a vertex read off the context of the tables** (`vertexMarksData`). -/
def vertexMarksT (lo : ℕ → Bool) (c : TyCtx) (v : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  vertexMarksData
    (fun pos => if pos.2.1 = 0 then nodeLabelT c.2.2.2.2.2.1.1.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2 pos.1 else (0, 0))
    (ownEndTest (couponEndT c.1 lo c.2.2.2.2.2.1) (fun s => decide (s ∈ c.2.2.1)) (fun x => decide (x ∈ c.2.2.2.1)))
    (readLabelT c.2.2.2.2.2.1.1) (fun lab => !decide (lab ∈ c.2.2.2.2.1))
    (c.2.1.carried.getD v []) (c.2.1.reads.getD v []) (rowStartsT c.2.1.expr (c.1.getD v (.inl 0, [])).2)

/-- **The typing starts of a state read off the context of the tables**, at variable offsets. -/
def typingMarksT (lo : ℕ → Bool) (c : TyCtx) (offs : List (ℕ × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  marksAtOffsets (vertexMarksT lo c) offs

/-- **The context of the tables of a state**, from its tables, free legs, cuts and labels the nodes start. -/
def tyCtxOf (p : MacroState) (tb : TrackNodeTables) (legs : List (CEnd × StartRep)) (cuts : List (ℕ × ℕ))
    (nsl : List StrandStart) : TyCtx :=
  (p.1.2.2, (tb, (legs.map Prod.fst, (cuts, (nsl, (sCtxOf p, ((ribbonProgram p).length, freshRibbon p)))))))

/-- **The typing starts read off the context of a state**: the own positions selected by the test at their ends,
labelled by the nodes of their segments, and the reads of the labels not listed, labelled by the places of their
starts. -/
theorem vertexMarksT_tyCtxOf (lo : ℕ → Bool) (p : MacroState) (tb : TrackNodeTables) (legs : List (CEnd × StartRep))
    (cuts : List (ℕ × ℕ)) (nsl : List StrandStart) (v : ℕ) :
    vertexMarksT lo (tyCtxOf p tb legs cuts nsl) v =
      vertexMarksData (ownLabel p)
        (ownEndTest (couponEndB lo p) (fun s => decide (s ∈ legs.map Prod.fst)) (fun x => decide (x ∈ cuts)))
        (readLabel p) (fun lab => !decide (lab ∈ nsl)) (tb.carried.getD v []) (tb.reads.getD v [])
        (rowStartsT tb.expr (vertexAt p v).2) := by
  show vertexMarksData
      (fun pos => if pos.2.1 = 0 then nodeLabelT (labelTable p).1 (ribbonProgram p).length (freshRibbon p) pos.1
        else (0, 0))
      (ownEndTest (couponEndT p.1.2.2 lo (sCtxOf p)) (fun s => decide (s ∈ legs.map Prod.fst))
        (fun x => decide (x ∈ cuts)))
      (readLabelT (labelTable p)) (fun lab => !decide (lab ∈ nsl)) (tb.carried.getD v []) (tb.reads.getD v [])
      (rowStartsT tb.expr (vertexAt p v).2) = _
  have hl : (fun pos : ℕ × ℕ × Bool => if pos.2.1 = 0 then
      nodeLabelT (labelTable p).1 (ribbonProgram p).length (freshRibbon p) pos.1 else (0, 0)) = ownLabel p := by
    funext pos
    simp only [ownLabel, nodeLabelT_eq]
  rw [hl, couponEndT_eq, show readLabelT (labelTable p) = readLabel p from funext (readLabelT_eq p)]

/-- **No vertex starts a strand at a turn slot in its typing starts.** -/
theorem decoTypingNodeMarks_turns {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {K : Type} [Field K] [StarRing K] (NT : NodeTables R.signature) (T' : ReplayTable K) (Dd : ReplayDeco)
    (p : MacroState) (v : MacroVertex) : (decoTypingNodeMarks NT T' Dd p v).2 = [] :=
  nodeMarksOfF_turns NT T' Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v

/-! ## At the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
  (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
  (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
  (hs : routeShapes X p)

include hT hprobes typed hlabels hLC hs in
open Classical in
/-- **The typing starts of a vertex of the respelled terminal state of the route from the tables**
(Lemma 14.34): at the context of tables agreeing with the decorated replay of the route, of free
legs listing the legs at
which strands start, of the cuts of the circles and of labels a node starts exactly when it is listed (at the labels of
the places of the drawing), the typing starts of every vertex read off the context are its typing starts. -/
theorem vertexMarksT_route {K : Type} [Field K] [StarRing K]
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) (b : ℕ) {tb : TrackNodeTables}
    (htb : tb.Of X' (routeTableSide X).NT T' (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) b
      (respellState p))
    {legs : List (CEnd × StartRep)}
    (hlegs : ∀ s, s ∈ legs.map Prod.fst ↔ LegStart (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p) s)
    {cuts : List (ℕ × ℕ)}
    (hcuts : cuts = circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p))
    {nsl : List StrandStart}
    (hnsl : ∀ lab, (∃ y ∈ drawingStarts (respellState p), positionLabel (respellState p) y = some lab) →
      (lab ∈ nsl ↔ (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    {vi : ℕ} (hvi : vi < (respellState p).1.2.2.length) :
    vertexMarksT (routeTableSide X).NT.listOne (tyCtxOf (respellState p) tb legs cuts nsl) vi =
      (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p) (respellState p)
        (vertexAt (respellState p) vi)).1 := by
  have hroute := routeTypingMarks_vertex hT hprobes typed hlabels hLC hs X' T'
    (legB := fun s => decide (s ∈ legs.map Prod.fst)) (cutB := fun x => decide (x ∈ cuts))
    (keepF := fun lab => !decide (lab ∈ nsl)) (fun s => by simp only [decide_eq_true_eq]; exact hlegs s)
    (fun x => by simp only [decide_eq_true_eq, hcuts]) (fun lab hlab => by
      show (!decide (lab ∈ nsl)) = !decide _
      rw [decide_eq_decide.mpr (hnsl lab hlab)]) hvi
  have hC : tb.carried.getD vi [] = (decoCarriedOf X' (routeTableSide X).NT T' (routeDeco X p) (respellState p)
      (vertexAt (respellState p) vi)).map Prod.snd := by
    rw [htb.carried]
    exact getD_map_range _ _ _ hvi
  have hM : tb.reads.getD vi [] = nodeCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) vi := by
    rw [htb.reads]
    exact getD_map_range _ _ _ hvi
  have hS : rowStartsT tb.expr (vertexAt (respellState p) vi).2 =
      readStartsOf (routeDeco X p) (respellState p) (vertexAt (respellState p) vi) := by
    unfold rowStartsT readStartsOf
    rw [htb.expr.starts]
    refine List.filter_congr fun st hst => ?_
    have he := htb.expr.ends st (by rw [htb.expr.starts]; exact hst)
    exact decide_eq_decide.mpr (by simp only [readPort, he])
  rw [vertexMarksT_tyCtxOf, hroute, hC, hM, hS]

include hT hprobes typed hlabels hLC hs in
/-- **The typing starts of the compiled respelled terminal state of the route from the tables**
(Lemma 14.34): at the context of tables agreeing with the decorated replay of the route, of the free
legs, of the cuts of
the circles and of the labels the nodes start, the typing starts read off the context at the variable offsets of the
tracking elimination are the starts of the compiled state with the typing starts of its vertices. -/
theorem typingMarksT_route {K : Type} [Field K] [StarRing K]
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a) (b : ℕ) {tb : TrackNodeTables}
    (htb : tb.Of X' (routeTableSide X).NT T' (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) b
      (respellState p))
    {legs : List (CEnd × StartRep)}
    (hlegs : ∀ s, s ∈ legs.map Prod.fst ↔ LegStart (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p) s)
    {cuts : List (ℕ × ℕ)}
    (hcuts : cuts = circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p))
    {nsl : List StrandStart}
    (hnsl : ∀ lab, (∃ y ∈ drawingStarts (respellState p), positionLabel (respellState p) y = some lab) →
      (lab ∈ nsl ↔ (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    typingMarksT (routeTableSide X).NT.listOne (tyCtxOf (respellState p) tb legs cuts nsl)
        (finalKt X' (routeTableSide X).NT T' (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).2.2.2.2 =
      (finalM X' (routeTableSide X).NT T' (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts
        nodeTurns nodeCarried (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p)) (respellState p)).2.1 :=
  Eq.symm (finalM_marks_offsets X' (routeTableSide X).NT T' (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) nodePorts
    nodeTurns nodeCarried (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p)) (respellState p)
    (vertexMarksT (routeTableSide X).NT.listOne (tyCtxOf (respellState p) tb legs cuts nsl))
    (fun _ hv => Eq.symm (vertexMarksT_route hT hprobes typed hlabels hLC hs X' T' hpos b htb hlegs hcuts hnsl hv))
    (fun v _ => decoTypingNodeMarks_turns _ T' _ _ v))

end Route

end SymPlGH.Record.Direct.CutGraph
