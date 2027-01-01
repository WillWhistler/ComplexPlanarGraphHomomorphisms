module

public import SymPlGH.Even.Direct.Elim.ElimFrameNodes
public import SymPlGH.Even.Direct.Elim.ElimOwnerTurns
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteCarriedCover
public import SymPlGH.Even.Direct.Route.RouteStartFacts
public import SymPlGH.Even.Direct.Route.RouteStartCover

/-!
# The nodes of the route in order for the typing at the twists of the frames

Lemma 14.34, with Lemma 14.24.

A decorated replay whose ribbons carry their segments reads the word of every port off the letters of its segments
(`segsLetters_portSegsW`). The derived decorated replay does so at every ribbon (`derivedDeco_ribbonSegsAll`), its
coupon nodes start their leaving segments at the unit (`derivedDeco_leaveOne`), and its compiled word program ends in
the empty word (`derivedDeco_empty`). At the respelled terminal state of the route every node of the decorated replay
of the route is then in order for the typing at the twists of the frames (`elimInv_routeNodes`): its coupon nodes are
occurrences of empty input (`routeDeco_couponNodes`), their typing starts the readers of their leaving letters and the
reads of the labels no node starts (`routeDeco_couponMarks`), the unit at the read runs of the typing flags, their read
runs read and their start pieces cutting the words of their ribbons; the ports of its nodes are distinct
(`routeDecoNodes_portsNodup`), and its nodes are good off their twists (`nodesGood₀_routeNodes`). With the labels of
the typing starts of the compiled state distinct, every run of the elimination is typed at the lifts of its row at the
lifts of the elimination (`portsTypedL_routeNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A port reads the word of its ribbon off the letters of its segments** when its ribbon carries its segments. -/
theorem segsLetters_portSegsW (Dd : ReplayDeco) (p : MacroState) (X : CompressedExpansion R₀.signature) (q : ℕ × Bool)
    (hrib : segDecoWord (Dd.prog p) (Dd.segsAt p (Dd.addrOf p q.1)) = (Dd.prog p).word (Dd.addrOf p q.1)) :
    segsLetters X.letterOf (Dd.prog p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (Dd.words p) (Dd.addrOf p) q := by
  have hs : segDecoWord (Dd.prog p) (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q) =
      decoWordAt (Dd.prog p) (Dd.addrOf p q.1) (!q.2) := by
    obtain ⟨e, b⟩ := q
    cases b
    · simp only [portSegsAt, Bool.false_eq_true, ↓reduceIte, Bool.not_false, decoWordAt]
      exact hrib
    · simp only [portSegsAt, ↓reduceIte, Bool.not_true, decoWordAt, Bool.false_eq_true]
      rw [segDecoWord_dualSegs, hrib]
  have hm : (decoWordAt (Dd.prog p) (Dd.addrOf p q.1) (!q.2)).map Prod.fst =
      portWordAt (Dd.words p) (Dd.addrOf p q.1, q.2) := by
    rw [map_fst_decoWordAt (Dd.words p) (Dd.prog p) (fun a => word_eraseDecorated _ a), Bool.not_not]
  have hw : portSegsW (Dd.segsOf p) q = segPairs (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q) :=
    portSegsW_segPairs (Dd.segsAt p) (Dd.addrOf p) q
  rw [hw, segsLetters_segPairs, hs, hm]
  rfl

end Generic

section Derived

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum)

/-- **Every ribbon of the derived decorated replay carries its segments**: they are the occurrences of its word. -/
theorem derivedDeco_ribbonSegsAll (p : MacroState) (e : ℕ) :
    segDecoWord ((derivedDeco NT dd).prog p) ((derivedDeco NT dd).segsAt p ((derivedDeco NT dd).addrOf p e)) =
      ((derivedDeco NT dd).prog p).word ((derivedDeco NT dd).addrOf p e) := by
  show segDecoWord (compressDeco (derivedProg dd) wrapperAddr p) (derivedSegs NT dd p (wrapperAddr p e)) = _
  rw [derivedSegs_wrapperAddr]
  exact segDecoWord_occSegs (plain_compressDeco (plain_derivedProg dd p)) _ _

/-- **A coupon node of the derived decorated replay starts its leaving segments at the unit.** -/
theorem derivedDeco_leaveOne (p : MacroState) (v : MacroVertex) (l : ℕ) (hl : v.1 = .inl l) :
    ∀ s ∈ v.2.flatMap (portSegsAt ((derivedDeco NT dd).segsAt p) ((derivedDeco NT dd).addrOf p)),
      s.2.2.1 = true → (derivedDeco NT dd).memOf p v s = .one := by
  intro s hs hd
  obtain ⟨kind, row⟩ := v
  simp only at hl
  subst hl
  show derivedMem NT dd p (.inl l, row) s = _
  have hs' : s ∈ row.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) := hs
  unfold derivedMem
  simp only [hs', hd, ↓reduceIte]

/-- **The compiled word program of the derived decorated replay ends in the empty word.** -/
theorem derivedDeco_empty (p : MacroState) :
    (compressWords (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf p).word
      ((derivedDeco NT dd).progOf p).length = [] :=
  compressWords_empty (derivedProg dd) wrapperAddr p fun s _ => wrapperAddr_lt_derivedProg dd p s.1

end Derived


section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The decorated program of the respelled state in the decorated replay of the route. -/
abbrev routeDecoProg (p : MacroState) : DecoProgram :=
  compressDeco (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)

/-- The starts of the nodes in the decorated replay of the route: their typing starts. -/
abbrev routeDecoNodeMarks (p : MacroState) : MacroState → MacroVertex → StartMarks :=
  decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)

/-- The flags of the unit read runs in the decorated replay of the route: its typing flags. -/
abbrev routeDecoFlags (p : MacroState) : MacroState → ℕ × Bool → List Bool :=
  typingFlags (routeTableSide X).NT (routeDeco X p)

/-- The instrumented node of a vertex of the respelled state in the decorated replay of the route. -/
abbrev routeDecoNodeW (hpos : ∀ a, 0 < (routeRd X).readerCount a) (p : MacroState) (v : MacroVertex) :
    NodeW (routeRd X) :=
  nodeW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
    (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
    (nodeCarriedOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
      (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
      (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT))
    (respellState p) v

/-- **The instrumented nodes of the respelled state with their starts** in the decorated replay of the route. -/
abbrev routeDecoNodes (hpos : ∀ a, 0 < (routeRd X).readerCount a) (p : MacroState) :
    List (List (ℕ × Bool) × (NodeW (routeRd X) × StartMarks)) :=
  decoNodesM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) (respellState p)

/-- **The ports of the respelled state read the words of their ribbons off the letters of their segments** in the
decorated replay of the route. -/
theorem routeDeco_segLetters (p : MacroState) (q : ℕ × Bool) :
    segsLetters (routeEx X).letterOf (routeDecoProg X p) (portSegsW ((routeDeco X p).segsOf (respellState p)) q) =
      portWordLetters (routeEx X) (routeDecoWords X p) ((routeDeco X p).addrOf (respellState p)) q :=
  segsLetters_portSegsW (routeDeco X p) (respellState p) (routeEx X) q (derivedDeco_ribbonSegsAll _ _ _ q.1)

open Classical in
/-- **A coupon node not of list one starts at the readers of its leaving letters and at the reads of the labels no
node starts** in the decorated replay of the route. -/
theorem routeDeco_couponMarks {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) (l : ℕ) (hl : v.1 = .inl l)
    (h1 : (routeTableSide X).NT.listOne l = false) :
    routeDecoNodeMarks X p (respellState p) v =
      (couponMarks (routeDecoProg X p) 1 (v.2.flatMap (portSegsAt ((routeDeco X p).segsAt (respellState p))
        ((routeDeco X p).addrOf (respellState p)))) ++
        (readsMarks (routeDecoProg X p) (readEnd (routeDecoProg X p)) v.2
          (nVars (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState p).1.1
            (routeDecoWords X p) ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).raOf (respellState p)) v))
          (startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))).filter
          (fun m => !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) m.1)), []) := by
  have hown := routeOwnStarts_below X hT hprobes typed hlabels hLC hshp hv
  refine Prod.ext ?_ ?_
  · unfold routeDecoNodeMarks decoTypingNodeMarks
    rw [typingMarks_eq_own_reads _ _ _ _ _ _ hown]
    obtain ⟨kind, row⟩ := v
    simp only at hl
    subst hl
    simp [nodeStartMarksF, nodeReadsBaseF, h1]
  · unfold routeDecoNodeMarks decoTypingNodeMarks typingMarks
    exact nodeMarksOfF_turns _ _ _ _ _ _ _ _ _ _

/-- **The ports of the nodes of the decorated replay of the route are distinct** at the respelled state of a terminal
state. -/
theorem routeDecoNodes_portsNodup {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    ((routeDecoNodes X hpos p).flatMap Prod.fst).Nodup := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  exact decoNodesM_portsNodup _ _ _ _ _ _ _ _ _ _ _ hT'.wellFormed hT'.opposite

open Classical in
/-- **Every node of the decorated replay of the route is in order for the typing at the twists of the frames**
(Lemmas 14.24 and 14.34): at the respelled state of a terminal state of the route, the ports of
the nodes distinct, the read cups and caps at the ports reading at the lifts before their letters, and every owner node
in order. -/
theorem elimInv_routeNodes {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (wp : CExpr (routeRd X).signature → List ℕ) (st : ℕ × ℕ → H × Fin (routeRd X).letters) (tw : ℕ → H)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hpn : ((routeDecoNodes X hpos p).flatMap Prod.fst).Nodup)
    (hslots : ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      SlotsAt TL (routeEx X) (routeDecoWords X p) wp (portAt ((routeDeco X p).addrOf (respellState p)) q))
    (hown : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv TL (routeEx X) (routeDecoWords X p) wp st tw (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        ((routeDeco X p).rrOf (respellState p))
        (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v), routeDecoNodeMarks X p (respellState p) v))) :
    ∀ n ∈ routeDecoNodes X hpos p,
      ElimInv TL (routeEx X) (routeDecoWords X p) wp st tw (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        ((routeDeco X p).rrOf (respellState p)) n := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  refine elimInv_decoNodesM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) TL wp st tw hmate hdual (respellState p) hL.plain
    (derivedDeco_empty _ _ _) (routeDeco_segLetters X p) (fun v hv l hl => ?_) hpn hL.readRuns
    (routeDeco_readCuts X hT hprobes) hslots (fun v _ l hl => derivedDeco_leaveOne _ _ _ v l hl)
    (fun lab => !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (fun v _ l _ k' i hk hi h => ?_)
    (fun v hv l hl => routeDeco_couponMarks X hT hprobes typed hlabels hLC hshp hv l hl
      (routeDeco_couponNodes X hT hprobes typed v hv l hl).1) hown
  · obtain ⟨h1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed v hv l hl
    exact ⟨h1, k, hk, hin, hout⟩
  · obtain ⟨hr, ht⟩ := typingFlags_getD _ _ _ _ i h
    rw [List.getD_eq_getElem _ _ hi] at ht
    exact ⟨hr, fun t htw => by simpa using ht t htw⟩

/-- The compiled state of the respelled state with its starts in the decorated replay of the route. -/
abbrev routeDecoFinal (hpos : ∀ a, 0 < (routeRd X).readerCount a) (p : MacroState) : NodeW (routeRd X) × StartMarks :=
  decoNodesFinal (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) (respellState p)

/-- The twists of the frames of the elimination of the respelled state in the decorated replay of the route, each
equation read at the leaves of its cap state at the lifts of the elimination. -/
abbrev routeDecoTwist {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL : LiftedLetters RT (routeRd X).letters H) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (p : MacroState) :
    ℕ → H :=
  decoTwist (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) TL (respellState p)

/-- The lifts of the elimination of the respelled state in the decorated replay of the route, keyed by rows. -/
abbrev routeDecoLift {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL : LiftedLetters RT (routeRd X).letters H) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (p : MacroState) :
    List (ℕ × Bool) → H :=
  decoLift (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) TL (respellState p)

open Classical in
/-- **The runs typed at the twists of the frames at the route** (Lemmas 14.24 and 14.34): at
the respelled state of a terminal state of the route, in the decorated replay of the route, the start readers of the
labels of the compiled state at the lift one (its labels distinct), the ports of the nodes distinct, the read cups and
caps at the ports reading at the lifts before their letters and every owner node in order: every run of every initial
node and of every cap state of the elimination is typed at the lifts of its row at the lifts of the elimination, at the
twists of the frames. -/
theorem portsTypedL_routeNodes {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hshp : routeShapes X p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (wp : CExpr (routeRd X).signature → List ℕ) (tw : ℕ → H) (a₀ : ℕ × ℕ → Fin (routeRd X).letters)
    (hmate : ∀ x : Letter, TL.σ ((routeEx X).letterOf (dualLetter x)) = (TL.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (TL.lo (TL.σ ((routeEx X).letterOf x)) ((routeEx X).letterOf (dualLetter x))) =
        RT.letterSort (TL.lo 1 ((routeEx X).letterOf x)))
    (hslots : ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      SlotsAt TL (routeEx X) (routeDecoWords X p) wp (portAt ((routeDeco X p).addrOf (respellState p)) q))
    (hlab : ((routeTypingMarks X p
      (nodePortsDeco (routeDeco X p).addrOf (routeDeco X p).segsAt (routeDeco X p).memOf (routeDecoFlags X p))
      (nodeTurnsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).segsAt
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
          (stripLetterVal (routeDeco X p).segsAt)) (routeRail X))
      (nodeCarriedOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
        (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
        (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
          (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
        ((routeDeco X p).resetFlags (routeTableSide X).NT))).1.map
        Prod.fst).Nodup)
    (hown : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ b,
      ElimInv TL (routeEx X) (routeDecoWords X p) wp
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀) tw
        (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
        ((routeDeco X p).rrOf (respellState p))
        (v.2, (substW (AccTerm.shiftFrame b) (routeDecoNodeW X hpos p v), routeDecoNodeMarks X p (respellState p) v))) :
    (∀ s ∈ routeDecoNodes X hpos p,
        PortsTypedL TL (routeEx X) (routeDecoWords X p)
          (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
          tw (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).addrOf (respellState p))
          (routeDecoTwist X TL hpos p) (routeDecoLift X TL hpos p s.1) (mapSnd Prod.fst s)) ∧
      CapPortsAllL TL (routeEx X) (routeDecoWords X p)
        (routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀)
        tw (routeDecoProg X p) ((routeDeco X p).segsOf (respellState p))
        ((routeDeco X p).progOf (respellState p)).length ((routeDeco X p).addrOf (respellState p))
        ((routeDeco X p).entOf (respellState p)) (routeDecoTwist X TL hpos p) (respellState p).1.ribbonNames.length
        ((routeDecoNodes X hpos p).map (mapSnd Prod.fst)) :=
  portsTypedL_decoNodesL (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeDecoNodeMarks X p) (routeDecoFlags X p) TL wp tw a₀ (respellState p)
    (respellState_terminal (routeTable X (routeTyping X)) p hT hprobes)
    (routeDeco_laws X hT hprobes typed hlabels hLC).passage hmate (routeDeco_segLetters X p)
    (derivedDeco_empty _ _ _) hlab
    (elimInv_routeNodes X hT hprobes typed hlabels hLC hshp hpos TL wp _ tw hmate hdual (routeDecoNodes_portsNodup X hT
      hprobes hpos) hslots hown) (routeDecoNodes_portsNodup X hT hprobes hpos)

end Route

end SymPlGH.Record.Direct
