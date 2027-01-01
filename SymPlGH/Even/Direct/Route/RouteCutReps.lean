module

public import SymPlGH.Even.Direct.Route.RouteCutIslands
public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.MacroReplay

/-!
# The node representations of the route over the words with the cuts

Lemmas 14.34 and 14.37 (the cut writer appends the pieces of the cuts
after the program of the drawing), Lemma 14.34.

The word program with the cuts extends the program of the drawing (`routeWords_cut_extends`), and the expression of a
node reads words only at addresses of the program of the drawing: its ribbons, its recipe words and the pieces of their
spines (`CWordsBelow`, `cWordsBelow_nodeExpr`). So the expression of a node is the same over the two programs
(`nodeExpr_cut_eq`), its expansion is the same (`expandVars_eq_of_wordsBelow`), and a node represented over the words of
the drawing is represented over the words with the cuts (`nodeRep_cut`). At the route, every node of the respelled
final state is represented over the words with the cuts (`routeTableSide_reps_cut`); at the final states of a replay
that write the empty live map and are typed at the typing of the route this is the field `reps` of the data of the
labelled route (`routeReplay_reps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle

variable {n : ℕ} {S : CouponSignature n}

/-! ## Expressions reading words below an address -/

/-- **The words of a compressed expression are read below `N`**: every identity, cup, cap and table reads a word at an
address below `N`. -/
def CWordsBelow (N : ℕ) : CExpr S → Prop
  | .table _ s t => s.1 < N ∧ t.1 < N
  | .identity w => w.1 < N
  | .cup w => w.1 < N
  | .cap w => w.1 < N
  | .comp f g => CWordsBelow N f ∧ CWordsBelow N g
  | .tensor f g => CWordsBelow N f ∧ CWordsBelow N g
  | _ => True

/-- **The expansion of an expression reading words below `N`** is the same over two programs with the same words below
`N`. -/
theorem expandVars_eq_of_wordsBelow (X : CompressedExpansion S) {ws ws' : WordProgram} {N : ℕ}
    (hw : ∀ i, i < N → ws.word i = ws'.word i) :
    ∀ {c : CExpr S}, CWordsBelow N c → CExpr.expandVars X ws c = CExpr.expandVars X ws' c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .table l s t, h => by
      have es : portWordAt ws s = portWordAt ws' s := by unfold portWordAt; rw [hw s.1 h.1]
      have et : portWordAt ws t = portWordAt ws' t := by unfold portWordAt; rw [hw t.1 h.2]
      simp only [CExpr.expandVars]
      rw [es, et]
  | .identity w, h => by
      have e : portWordAt ws w = portWordAt ws' w := by unfold portWordAt; rw [hw w.1 h]
      simp only [CExpr.expandVars]
      rw [e]
  | .cup w, h => by
      have e : portWordAt ws w = portWordAt ws' w := by unfold portWordAt; rw [hw w.1 h]
      simp only [CExpr.expandVars]
      rw [e]
  | .cap w, h => by
      have e : portWordAt ws w = portWordAt ws' w := by unfold portWordAt; rw [hw w.1 h]
      simp only [CExpr.expandVars]
      rw [e]
  | .comp f g, h => by
      simp only [CExpr.expandVars, expandVars_eq_of_wordsBelow X hw h.1, expandVars_eq_of_wordsBelow X hw h.2]
  | .tensor f g, h => by
      simp only [CExpr.expandVars, expandVars_eq_of_wordsBelow X hw h.1, expandVars_eq_of_wordsBelow X hw h.2]

/-- A tensor of expressions with words below `N` has words below `N`. -/
theorem cWordsBelow_tensorList {N : ℕ} : ∀ (cs : List (CExpr S)) {r : CExpr S}, (∀ c ∈ cs, CWordsBelow N c) →
    tensorList cs = some r → CWordsBelow N r
  | [], _, _, h => by simp [tensorList] at h
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c List.mem_cons_self
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact ⟨hc c List.mem_cons_self,
        cWordsBelow_tensorList (c' :: cs) (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hr'⟩

/-- Fresh pieces of addresses below `N` have words below `N`. -/
theorem cWordsBelow_zipWith_freshPiece (rl : Letter → Fin n) (ws : WordProgram) {N : ℕ} :
    ∀ (flags : List Bool) (pieces : List ℕ), (∀ c ∈ pieces, c < N) →
      ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) flags pieces, CWordsBelow N c
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b :: flags, x :: pieces, hp, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · unfold freshPiece
        split_ifs
        · exact ⟨hp x List.mem_cons_self, trivial⟩
        · exact hp x List.mem_cons_self
      · exact cWordsBelow_zipWith_freshPiece rl ws flags pieces (fun c hc => hp c (List.mem_cons_of_mem _ hc)) c h

/-- **A table of list `1` with the readers of its fresh outputs reads its words at its addresses and below.** -/
theorem cWordsBelow_tableExpr (NT : NodeTables S) (ws : WordProgram) (l : ℕ) {s t N : ℕ} (hs : s < N)
    (ht : t < N) : CWordsBelow N (tableExpr NT ws l s t) := by
  unfold tableExpr
  split
  · rename_i r hr
    refine ⟨⟨hs, ht⟩, ?_⟩
    unfold freshReadOf at hr
    split_ifs at hr
    exact cWordsBelow_tensorList _ (cWordsBelow_zipWith_freshPiece _ _ _ _ fun c hc =>
      lt_of_le_of_lt (le_of_mem_catSpine _ _ _ c hc) ht) hr
  · exact ⟨hs, ht⟩

/-- **The readers of the read inputs of a table read words at its source address and below.** -/
theorem cWordsBelow_inReadOf {NT : NodeTables S} {ws : WordProgram} {l s t N : ℕ} (hs : s < N) {ri : CExpr S}
    (h : inReadOf NT ws l s t = some ri) : CWordsBelow N ri := by
  unfold inReadOf at h
  split at h
  · cases h
  · split_ifs at h
    exact cWordsBelow_tensorList _ (cWordsBelow_zipWith_freshPiece _ _ _ _ fun c hc =>
      lt_of_le_of_lt (le_of_mem_catSpine _ _ _ c hc) hs) h

/-- **A coupon of an owner reads its words at its addresses and below.** -/
theorem cWordsBelow_couponExpr (NT : NodeTables S) (ws : WordProgram) (l : ℕ) {s t N : ℕ} (hs : s < N)
    (ht : t < N) : CWordsBelow N (couponExpr NT ws l s t) := by
  unfold couponExpr
  split_ifs
  · split
    · rename_i ri hri
      exact ⟨cWordsBelow_inReadOf hs hri, cWordsBelow_tableExpr NT ws l hs ht⟩
    · exact cWordsBelow_tableExpr NT ws l hs ht
  · split
    · rename_i k _
      split
      · rename_i r hr
        refine ⟨trivial, trivial, ⟨trivial, ?_⟩⟩
        unfold decoderLeg at hr
        split_ifs at hr
        split at hr
        · split_ifs at hr with hcr
          cases hr
          exact lt_trans hcr.2.1 ht
        · cases hr
      · exact ⟨trivial, trivial, trivial⟩
    · exact hs

/-- The translated recipe has words below `N` when its addresses and coupons do. -/
theorem cWordsBelow_translateRecipeAt (ra : ℕ → ℕ) (cp : ℕ → ℕ → ℕ → CExpr S) (N : ℕ) (hra : ∀ w, ra w < N)
    (hcp : ∀ l s t, CWordsBelow N (cp l (ra s) (ra t))) :
    ∀ r : SymPlGH.Record.Direct.Expr, CWordsBelow N (translateRecipeAt ra cp r)
  | .coupon l s t => hcp l s t
  | .identity w => hra w
  | .cup w => hra w
  | .cap w => hra w
  | .comp f g => ⟨cWordsBelow_translateRecipeAt ra cp N hra hcp f, cWordsBelow_translateRecipeAt ra cp N hra hcp g⟩
  | .tensor f g => ⟨cWordsBelow_translateRecipeAt ra cp N hra hcp f,
      cWordsBelow_translateRecipeAt ra cp N hra hcp g⟩

/-- A translation depends on its coupons only at the recipe addresses. -/
theorem translateRecipeAt_congr (ra : ℕ → ℕ) {cp₁ cp₂ : ℕ → ℕ → ℕ → CExpr S}
    (h : ∀ l s t, cp₁ l (ra s) (ra t) = cp₂ l (ra s) (ra t)) :
    ∀ r : SymPlGH.Record.Direct.Expr, translateRecipeAt ra cp₁ r = translateRecipeAt ra cp₂ r
  | .coupon l s t => h l s t
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by simp only [translateRecipeAt, translateRecipeAt_congr ra h f, translateRecipeAt_congr ra h g]
  | .tensor f g => by simp only [translateRecipeAt, translateRecipeAt_congr ra h f, translateRecipeAt_congr ra h g]

/-! ## The nodes over the words with the cuts -/

section Nodes

variable {K : Type} [Field K] [StarRing K]

/-- **The expression of a node reads its words below `N`** when the nodes of list `1` are identities and its recipe
addresses are below `N`. -/
theorem cWordsBelow_nodeExpr (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ)
    (hNT : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false)) {N : ℕ} (hN : 0 < N)
    (hra : ∀ w, ra w < N) (v : MacroVertex) : CWordsBelow N (nodeExpr NT T ws₀ ws addr ra v) := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      unfold nodeExpr
      dsimp only
      split_ifs
      · rw [hNT]
        exact hN
      · split
        · exact ⟨trivial, trivial, trivial⟩
        · exact hN
  | inr r =>
      exact cWordsBelow_translateRecipeAt ra (couponExpr NT ws) N hra
        (fun l s t => cWordsBelow_couponExpr NT ws l (hra s) (hra t)) r

/-- **The expression of a node is the same over two programs extending a common one** at the addresses of its ribbons
and its recipe words, when the nodes of list `1` are identities. -/
theorem nodeExpr_append (NT : NodeTables S) (T : ReplayTable K) (ws₀ : WordProgram) (P m₁ m₂ : WordProgram)
    (addr ra : ℕ → ℕ) (hNT : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hra : ∀ w, ra w < P.length) (v : MacroVertex) (hrow : ∀ q ∈ v.2, addr q.1 < P.length) :
    nodeExpr NT T ws₀ (P ++ m₁) addr ra v = nodeExpr NT T ws₀ (P ++ m₂) addr ra v := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      have hw : rowWord (P ++ m₁) addr row = rowWord (P ++ m₂) addr row := by
        unfold rowWord
        refine List.flatMap_congr fun q hq => ?_
        unfold portWordAt portAt
        rw [WordProgram.word_append P m₁ (hrow q hq), WordProgram.word_append P m₂ (hrow q hq)]
      unfold nodeExpr
      dsimp only
      rw [hNT, hNT, hw]
  | inr r =>
      exact translateRecipeAt_congr ra (fun l s t => couponExpr_append NT P m₁ m₂ l (hra s) (hra t)) r

omit [StarRing K] in
/-- **A node represented by one expression over one program is represented by another over another program and other
addresses**, when the two expressions have one expansion and the ports read the same words. -/
theorem nodeRep_transfer_expand {dim : Fin n → ℕ}
    {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K} {X : CompressedExpansion S}
    {D : ℕ → ℕ} {ws ws' : WordProgram} {addr addr' : ℕ → ℕ} {row : List (ℕ × Bool)} {c c' : CExpr S}
    {V : (ℕ → List ℕ) → K} (hE : CExpr.expandVars X ws c = CExpr.expandVars X ws' c')
    (hrw : rowWord ws addr row = rowWord ws' addr' row)
    (hrib : ∀ q ∈ row, ribbonWord ws addr q.1 = ribbonWord ws' addr' q.1)
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws') (D := D) (addr := addr') row c' V := by
  obtain ⟨F, hF, hV⟩ := h
  refine ⟨F, ?_, fun col hcol => hV col fun q hq => ?_⟩
  · rw [← hrw]
    unfold WDenotes Denotes
    rw [← hE]
    exact hF
  · have h' := hcol q hq
    rw [hrib q hq]
    exact h'

omit [StarRing K] in
/-- **A node represented over one program is represented over another with the same words below `N`**, when its
expression and its ribbons read below `N`. -/
theorem nodeRep_transfer {dim : Fin n → ℕ} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
    {X : CompressedExpansion S} {D : ℕ → ℕ} {ws ws' : WordProgram} {N : ℕ} (hw : ∀ i, i < N → ws.word i = ws'.word i)
    {addr : ℕ → ℕ} {row : List (ℕ × Bool)} {c : CExpr S} {V : (ℕ → List ℕ) → K} (hc : CWordsBelow N c)
    (hrow : ∀ q ∈ row, addr q.1 < N)
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c V) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws') (D := D) (addr := addr) row c V := by
  refine nodeRep_transfer_expand (expandVars_eq_of_wordsBelow X hw hc) ?_ (fun q hq => ?_) h
  · unfold rowWord
    refine List.flatMap_congr fun q hq => ?_
    unfold portWordAt portAt
    rw [hw _ (hrow q hq)]
  · unfold ribbonWord
    rw [hw _ (hrow q hq)]

omit [StarRing K] in
/-- A node representation transfers along an equality of expressions. -/
theorem nodeRep_of_eq {dim : Fin n → ℕ} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
    {X : CompressedExpansion S} {D : ℕ → ℕ} {ws : WordProgram} {addr : ℕ → ℕ} {row : List (ℕ × Bool)}
    {c₁ c₂ : CExpr S} {V : (ℕ → List ℕ) → K} (e : c₁ = c₂)
    (h : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c₂ V) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) row c₁ V :=
  e ▸ h

end Nodes

/-! ## The node representations at the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The nodes of list `1` of the route are identities. -/
theorem routeTableSide_listOneNode : ∀ ws addr l row,
    (routeTableSide X).NT.listOneNode ws addr l row = .identity (0, false) :=
  fun _ _ _ _ => rfl

/-- **Every node of the respelled final state of the route is represented over the words with the
cuts** (Section 12): it is represented over the words of the drawing
(`routeTableSide_reps_respell`), and its expression reads
only the words of the drawing, which the words with the cuts extend. -/
theorem routeTableSide_reps_cut (cutsOf : MacroState → List (ℕ × ℕ)) {p : MacroState}
    (terminal : TerminalState (routeTable X (routeTyping X)) p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2,
      NodeRep (dim := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).letterDim)
        (mat := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signatureMat)
        (X := (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (ws := compressWords (drawingProgCut fun _ => cutsOf (respellState p)) drawingAddr (respellState p))
        (D := (routeTable X (routeTyping X)).alphabet.dim) (addr := drawingAddr (respellState p)) v.2
        (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState p).1.1
          (compressWords (drawingProgCut fun _ => cutsOf (respellState p)) drawingAddr (respellState p))
          (drawingAddr (respellState p)) (drawingRa (respellState p)) v)
        fun col => nodeScale (routeTable X (routeTyping X)) (fun _ _ => 1) (respellState p).1.1 v *
          vertexTensor (routeTable X (routeTyping X)).alphabet (respellState p).1.1 (macroWord (respellState p).1) col
            v := by
  intro v hv
  set p' := respellState p
  obtain ⟨⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := EvenDatumCore.routeWords_cut_extends cutsOf p'
  have hN : ∀ w, drawingRa p' w < (eraseDecorated (drawingProg p')).length := fun w => by
    unfold eraseDecorated
    rw [List.length_mapIdx]
    exact drawingRa_lt p' w
  have hrow : ∀ q ∈ v.2, drawingAddr p' q.1 < (eraseDecorated (drawingProg p')).length := fun q _ => by
    unfold eraseDecorated
    rw [List.length_mapIdx]
    exact (drawingProg_spec p' q.1).1
  have hpos : 0 < (eraseDecorated (drawingProg p')).length := by
    unfold eraseDecorated
    rw [List.length_mapIdx, length_drawingProg]
    omega
  have h := routeTableSide_reps_respell X terminal hprobes typed v hv
  have hc : CWordsBelow (eraseDecorated (drawingProg p')).length
      (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) p'.1.1
        (compressWords drawingProg drawingAddr p') (drawingAddr p') (drawingRa p') v) :=
    cWordsBelow_nodeExpr _ _ _ _ _ _ (routeTableSide_listOneNode X) hpos hN v
  have he : nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) p'.1.1
      (compressWords (drawingProgCut fun _ => cutsOf p') drawingAddr p') (drawingAddr p') (drawingRa p') v =
      nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) p'.1.1
        (compressWords drawingProg drawingAddr p') (drawingAddr p') (drawingRa p') v := by
    change nodeExpr _ _ _ (EvenDatumCore.routeWordsC cutsOf p') _ _ v = _
    rw [e₁, e₂]
    exact nodeExpr_append _ _ _ _ m₂ m₁ _ _ (routeTableSide_listOneNode X) hN v hrow
  refine nodeRep_of_eq he (nodeRep_transfer (fun i hi => ?_) hc hrow h)
  change (compressWords drawingProg drawingAddr p').word i = (EvenDatumCore.routeWordsC cutsOf p').word i
  rw [e₁, e₂, WordProgram.word_append _ m₁ hi, WordProgram.word_append _ m₂ hi]

/-- **The node representations of the respelled final states of a replay at the route** (Lemmas 14.34 and 14.37, the
field `reps` of the data of the labelled route): the final state writes the empty live map, so it is terminal with its
probes within its words (`terminalState_of_denotes`, `probesWithin_of_denotes`), and it is typed at the typing of the
route. -/
theorem routeReplay_reps (cutsOf : MacroState → List (ℕ × ℕ)) {G : Type} [CommGroup G]
    [Fintype (CommGroup.torsion G)] {k d : ℕ} {design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits}
    {shoreBit : Input D → ℕ → Bool}
    (den : ∀ x, StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt shoreBit x (trace D x).length) (design.replay.run x).1)
    (typed : ∀ x, (design.replay.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (x : Input D) :
    ∀ v ∈ (respellState (design.replay.run x).1).1.2.2,
      NodeRep (dim := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).letterDim)
        (mat := ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).signatureMat)
        (X := (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table)
        (ws := compressWords (drawingProgCut fun _ => cutsOf (respellState (design.replay.run x).1)) drawingAddr
          (respellState (design.replay.run x).1))
        (D := (routeTable X (routeTyping X)).alphabet.dim) (addr := drawingAddr (respellState (design.replay.run x).1))
        v.2
        (nodeExpr (routeTableSide X).NT (routeTable X (routeTyping X)) (respellState (design.replay.run x).1).1.1
          (compressWords (drawingProgCut fun _ => cutsOf (respellState (design.replay.run x).1)) drawingAddr
            (respellState (design.replay.run x).1))
          (drawingAddr (respellState (design.replay.run x).1)) (drawingRa (respellState (design.replay.run x).1)) v)
        fun col => nodeScale (routeTable X (routeTyping X)) (fun _ _ => 1)
            (respellState (design.replay.run x).1).1.1 v *
          vertexTensor (routeTable X (routeTyping X)).alphabet (respellState (design.replay.run x).1).1.1
            (macroWord (respellState (design.replay.run x).1).1) col v :=
  routeTableSide_reps_cut X cutsOf (terminalState_of_denotes (liveMapAt_final_count shoreBit x) (den x))
    (probesWithin_of_denotes (den x)) (typed x)

end Route

end SymPlGH.Record.Direct
