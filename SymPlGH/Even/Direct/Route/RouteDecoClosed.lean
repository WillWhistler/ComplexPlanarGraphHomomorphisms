module

public import SymPlGH.Even.Direct.CopyShapes
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.Route.RouteReadLetter
public import SymPlGH.Even.Direct.Compile.CompileCircleReads
public import SymPlGH.Even.Direct.OwnerCircleLinks
public import SymPlGH.Even.Direct.Even.EvenRouteFits
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions
public import SymPlGH.Even.Direct.Route.RouteDecoReads
public import SymPlGH.Even.Direct.Route.RouteIslandDecoders

/-!
# The closed expansion of the decorated replay at the route

Lemma 14.34 (the value of the record and its sum; each stored word has an immutable address).

At the respelled terminal state of the route the decorated replay writes the ribbons through the replay of the starts
and every recipe word as a copy of its tree in the drawing (`copyRel_derivedRa`). So the expression of every node is of
one shape over the words of the decorated replay and over the words of the drawing, with the same row words
(`sameShape_nodeExpr`), and a node represented over the words of the drawing (`routeTableSide_reps_respell`) is
represented over those of the decorated replay (`nodeRep_transfer_expand`). The compiled caps of the decorated replay
read their cut pieces, which spell the cap words (`WordsOK` at the caps, `sameValue_cutCap`), so the compiled
expression of the decorated replay with the readers at the cuts has a closed expansion (`expand_compressReplayC`,
`routeDeco_compileC_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Generic facts -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K} {X : CompressedExpansion S}
  {D : ℕ → ℕ}

/-- **A node represented by the identity at the empty address reads the empty word there.** -/
theorem word_zero_of_nodeRep {ws : WordProgram} {addr : ℕ → ℕ} {row : List (ℕ × Bool)} {V : (ℕ → List ℕ) → K}
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row (.identity (0, false)) V) :
    ws.word 0 = [] := by
  obtain ⟨F, ⟨e, ps, hE, -⟩, -⟩ := h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  have h1 := congrArg Sigma.fst hE.1
  have h2 : portWordAt ws (0, false) = [] := by simpa using h1
  simpa [portWordAt] using h2

end Generic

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

/-- **The compiled caps of the decorated replay of the route denote the functions of the caps** (Lemma 14.34): at every
cap of an owner of the respelled terminal state, the cut pieces of every cut spell the cap word,
the letter piece being one letter read by the reader of its letter. -/
theorem sameValue_routeDecoCap {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r,
      CExpr.SameValue ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).letterDim
        ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signatureMat (routeCompileX X)
        ((routeDeco X p).words (respellState p)) (.cap ((routeDeco X p).raOf (respellState p) w, false))
        (decoCapOf (routeTableSide X).NT (routeDeco X p) (respellState p) w) := by
  intro v hv r hr w hw
  have laws := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨hW, -, -⟩ := laws.owners v hv r hr
  obtain ⟨hcapW, hcuts⟩ := wordsOK_cap _ _ _ _ _ _ _ _ r hW w hw
  refine sameValue_cutCap _ _ _ fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  obtain ⟨-, hpre, hmid, hsuf, hone⟩ := hcuts c hc
  set P := (routeDeco X p).prog (respellState p) with hP
  set segs := (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w) with hsegs
  have hws : ∀ a, ((routeDeco X p).words (respellState p)).word a = (P.word a).map Prod.fst :=
    fun a => (word_eraseDecorated _ a).symm
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hone
  have hlen := (hcuts c hc).1
  have hsplit : segs = segs.take c.1 ++ ([segs.getD c.1 (0, false, false, 0)] ++ segs.drop (c.1 + 1)) := by
    rw [List.getD_eq_getElem _ _ hlen, List.singleton_append, ← List.drop_eq_getElem_cons hlen,
      List.take_append_drop]
  have hword : P.word c.2.1 ++ (P.word c.2.2.1 ++ P.word c.2.2.2) =
      P.word ((routeDeco X p).raOf (respellState p) w) := by
    rw [← hcapW, hsplit, segDecoWord_append, segDecoWord_append, hpre, hmid, hsuf]
  have hx' : ((routeDeco X p).words (respellState p)).word c.2.2.1 = [x.1] := by
    rw [hws, hx]
    rfl
  have hW' : ((routeDeco X p).words (respellState p)).word c.2.1 ++
      ([x.1] ++ ((routeDeco X p).words (respellState p)).word c.2.2.2) =
        ((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) w) := by
    rw [hws, hws, hws, ← hword, hx, List.map_append, List.map_append]
    rfl
  have h := readCutAt_of_cut (routeCompileX X) ((routeDeco X p).words (respellState p)) c.2
    ((routeDeco X p).raOf (respellState p) w) x.1 hx' hW' false
  simp only [readPorts, Bool.false_eq_true, ↓reduceIte] at h
  show ReadCutAt (routeCompileX X) ((routeDeco X p).words (respellState p))
    ((routeTableSide X).NT.readLetter
      ((portWordAt ((routeDeco X p).words (respellState p)) (c.2.2.1, false)).headD (0, false)))
    ((c.2.1, false), (c.2.2.1, false), (c.2.2.2, false))
    (portWordAt ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p) w, false))
  rw [routeTableSide_readLetter]
  exact h

/-- **The decorated replay of the route has a closed expansion** (Lemma 14.34): at the
respelled terminal state, the compiled expression of the decorated replay with the readers at the cuts expands to a
closed expression. -/
theorem routeDeco_compileC_closed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∃ (e : OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature [] []) (ps : List ℕ),
      CExpr.expandVars (routeCompileX X)
          (compressWords (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
          (compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
            (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)) =
        some (⟨[], [], e⟩, ps) := by
  set p' := respellState p with hp'
  set dd : MacroState → RecipeDatum := fun _ => routeRecipeDatum X p with hdd
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  -- the words of the decorated replay at the ribbons
  have hprog : ∀ e ∈ p'.1.ribbonNames, wrapperAddr p' e < (derivedProg dd p').length ∧
      (eraseDecorated (derivedProg dd p')).word (wrapperAddr p' e) = macroWord p'.1 e := by
    intro e he
    refine ⟨wrapperAddr_lt_derivedProg dd p' e, ?_⟩
    rw [← word_eraseDecorated, word_extends (derivedProg_eq dd _) (wrapperAddr_lt _ e)]
    exact ribbonLetters_of_history hT'.history he
  have hribD : ∀ e ∈ p'.1.ribbonNames,
      (compressWords (derivedProg dd) wrapperAddr p').word (wrapperAddr p' e) = macroWord p'.1 e := by
    intro e he
    change (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p')).word (wrapperAddr p' e) = _
    rw [← word_eraseDecorated, word_compressDeco_derived dd _ (wrapperAddr_lt_derivedProg dd _ e),
      word_extends (derivedProg_eq dd _) (wrapperAddr_lt _ e)]
    exact ribbonLetters_of_history hT'.history he
  -- the words of the drawing at the ribbons
  have starts : ∀ s ∈ labelStarts p', drawingAddr p' s.1 < (drawingProg p').length :=
    fun s _ => (drawingProg_spec p' s.1).1
  have hribd : ∀ e ∈ p'.1.ribbonNames,
      (compressWords drawingProg drawingAddr p').word (drawingAddr p' e) = macroWord p'.1 e := fun e _ => by
    rw [compressWords_word drawingProg drawingAddr p' starts (drawingProg_spec p' e).1, (drawingProg_spec p' e).2]
  -- the recipe words: copies in the drawing and in the decorated replay
  have hlenD : (p'.1.1.length + 1) < (compressWords drawingProg drawingAddr p').length := by
    obtain ⟨extra, he⟩ := (compressDeco_spec drawingProg drawingAddr p' starts).1
    have : (compressWords drawingProg drawingAddr p').length = (compressDeco drawingProg drawingAddr p').length := by
      simp [compressWords, eraseDecorated]
    rw [this, he]
    simp only [List.length_append, length_drawingProg, List.length_singleton]
    omega
  have hcopy : ∀ v ∈ p'.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses,
      CopyRel (compressWords drawingProg drawingAddr p') (compressWords (derivedProg dd) wrapperAddr p')
          (drawingRa p' w) (derivedRa dd p' w) ∧
        drawingRa p' w < (compressWords drawingProg drawingAddr p').length ∧
        derivedRa dd p' w < (compressWords (derivedProg dd) wrapperAddr p').length := by
    intro v hv r hr w hw
    have hwl : w < p'.1.1.length := addresses_lt _ r (hT'.wellFormed.recipes v hv r hr) w hw
    have hra : drawingRa p' w = w := Nat.min_eq_left hwl.le
    have hd : CopyRel p'.1.1 (compressWords drawingProg drawingAddr p') w w :=
      copyRel_of_getD w fun i hi => RouteCoupons.getD_compressWords_drawing p' (by omega)
    refine ⟨?_, by rw [hra]; omega, raOf_lt_routeDeco X p p' w⟩
    rw [hra]
    exact hd.symm.trans (copyRel_derivedRa dd p' (recipeAddrs_of_owner hv hr hw))
  -- the node representations over the words of the decorated replay
  have reps : ∀ v ∈ p'.1.2.2, NodeRep (dim := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).letterDim)
        (mat := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signatureMat)
        (X := routeCompileX X) (ws := compressWords (derivedProg dd) wrapperAddr p')
        (D := (routeTable X (routeTyping X)).alphabet.dim) (addr := wrapperAddr p') v.2
        (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) p'.1.1
          (compressWords (derivedProg dd) wrapperAddr p') (wrapperAddr p') (derivedRa dd p') v)
        fun col => nodeScale (routeTable X (routeTyping X)) (fun _ _ => 1) p'.1.1 v *
          vertexTensor (routeTable X (routeTyping X)).alphabet p'.1.1 (macroWord p'.1) col v := by
    intro v hv
    obtain ⟨vk, row⟩ := v
    have h := routeTableSide_reps_respell X hT hprobes typed (vk, row) hv
    have hport : ∀ q ∈ row, q.1 ∈ p'.1.ribbonNames := fun q hq => hT'.wellFormed.ports _ hv q hq
    have hrow : rowWord (compressWords drawingProg drawingAddr p') (drawingAddr p') row =
        rowWord (compressWords (derivedProg dd) wrapperAddr p') (wrapperAddr p') row := by
      unfold rowWord
      refine List.flatMap_congr fun q hq => ?_
      unfold portWordAt portAt
      rw [hribd _ (hport q hq), hribD _ (hport q hq)]
    refine nodeRep_transfer_expand ?_ hrow (fun q hq => ?_) h
    · refine (sameShape_nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) p'.1.1 (vk, row) hrow
        (fun l hl => ⟨routeDeco_coupon X hT _ hv l hl, fun ho => ?_⟩) (hcopy _ hv)).expandVars _
      have h0 : (compressWords (derivedProg dd) wrapperAddr p').word 0 = [] := by
        change (eraseDecorated (compressDeco (derivedProg dd) wrapperAddr p')).word 0 = []
        rw [← word_eraseDecorated, word_compressDeco_zero dd p']
        rfl
      rw [h0]
      simp only at hl ho
      subst hl
      have hL := routeDeco_coupon X hT _ hv _ rfl
      simp only [nodeExpr, hL, Bool.false_eq_true, ↓reduceIte, ← hp', ho] at h
      exact (word_zero_of_nodeRep h).symm
    · unfold ribbonWord
      rw [hribd _ (hport q hq), hribD _ (hport q hq)]
  -- the compiled caps
  have hcap := sameValue_routeDecoCap X hT hprobes typed hlabels hLC
  -- the closed expansion
  have turns := genuineTurns_datumExpansionAt (routeDatumAt X (routeTyping X)).lo
    ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (routeTableSide X).table
    ((routeDatumAt X (routeTyping X)).cupsGenuine (routeDatum_rangeSection X (routeTyping X)))
    ((routeDatumAt X (routeTyping X)).capsGenuine (routeDatum_rangeSection X (routeTyping X)))
    (routeTable X (routeTyping X)).alphabet.dim
  obtain ⟨ps, hE, -⟩ := expand_compressReplayC (routeTable X (routeTyping X)) turns (routeTableSide X).NT
    (fun _ _ => 1) (derivedProg dd) wrapperAddr (derivedRa dd) (decoCapOf (routeTableSide X).NT (routeDeco X p))
    hT' hprog ((routeDatumAt X (routeTyping X)).fit_compressWords (routeTable X (routeTyping X))
      (routeNames_old X (routeTyping X)) (derivedProg dd) wrapperAddr hT' hprog) reps hcap
  exact ⟨_, ps, hE⟩

end Route

end SymPlGH.Record.Direct
