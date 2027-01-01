module

public import SymPlGH.Even.Direct.TypingMarksEnds
public import SymPlGH.Even.Direct.Route.RouteCutCarriedOff
public import SymPlGH.Even.Direct.Route.RouteNodeLetters
public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.Cut.CutStartsRoute
public import SymPlGH.Even.Direct.LabelsCoveredReads

/-!
# The starts that type a vertex of the route, read off the drawing

Lemma 14.34 (of several starts of a strand one is chosen
and every further start equals its transported slot), Lemmas 14.34 and 14.37.

At the respelled terminal state of the route, in the decorated replay of the route, every vertex has the facts its
typing starts use (`ownerMarkFacts_route`, `couponMarkFacts_route`), its carried positions read letters labelled by
the nodes of their segments (`ownLabel_route`), and the letter pieces of its reads carry the labels of the places of
their starts (`readLabel_route`). So the typing starts of every vertex are read off the drawing
(`routeTypingMarks_vertex`): its carried positions selected by the test at their ends (the leaving places of a coupon
node; the free legs at which strands start and the readers of the cuts of an owner), labelled by the nodes of their
segments, then its reads of the labels no node starts, labelled by the places of their starts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CutGraph (MemberRead CEnd)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The positions carried by a recipe -/

section Positions

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature}
  {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {cw cv : ℕ → List AccTerm} {P : DecoProgram}

/-- **A carried position of a recipe is a letter position of a segment of one of its words**, when its cuts lie on
its cap words. -/
theorem mem_passCarried_pos : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    (∀ w ∈ r.addresses, ∀ c ∈ cutsAt w, c.1 < (segs (ra w)).length) →
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      ∃ a ∈ r.addresses, ∃ σ ∈ segs (ra a), ∃ i b, e.2.1 = (σ.1, i, b)
  | .coupon l s t, offW, offV, ms, _, e, he => by
      have hs : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have ht : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      simp only [passCarried] at he
      split_ifs at he with hl1
      · rcases List.mem_append.mp he with he | he
        · unfold inCarried at he
          split at he
          · obtain ⟨j, hj, -, hpos⟩ := CutGraph.mem_freshCarried_pos he
            exact ⟨s, hs, _, List.getElem_mem hj, 0, _, hpos⟩
          · simp at he
        · obtain ⟨j, hj, -, hpos⟩ := CutGraph.mem_freshCarried_pos he
          exact ⟨t, ht, _, List.getElem_mem hj, 0, _, hpos⟩
      · split at he
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨j, hj, i, hpos⟩ := CutGraph.mem_carriedAt_pos he
            exact ⟨s, hs, _, List.getElem_mem hj, i, _, hpos⟩
          · split at he
            · obtain ⟨j, hj, i, hpos⟩ := CutGraph.mem_carriedAt_pos he
              exact ⟨t, ht, _, List.mem_of_mem_dropLast (List.getElem_mem hj), i, _, hpos⟩
            · obtain ⟨j, hj, i, hpos⟩ := CutGraph.mem_carriedAt_pos he
              exact ⟨t, ht, _, List.getElem_mem hj, i, _, hpos⟩
        · simp at he
  | .identity _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, _, offV, ms, hcut, e, he => by
      have hw : w ∈ (Expr.cap w).addresses := by simp [Expr.addresses]
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨ci, hci, hcc⟩ := he
      have hcm : ci.1 ∈ cutsAt w := by
        rw [List.mem_zipIdx_iff_getElem?] at hci
        exact List.mem_of_getElem? hci
      have hlt := hcut w hw ci.1 hcm
      have hseg : (segs (ra w)).getD ci.1.1 (0, false, false, 0) = (segs (ra w))[ci.1.1] :=
        List.getD_eq_getElem _ _ hlt
      rcases hcc with rfl | rfl
      · exact ⟨w, hw, _, List.getElem_mem hlt, 0, ((segs (ra w))[ci.1.1]).2.1, by simp only [hseg]⟩
      · exact ⟨w, hw, _, List.getElem_mem hlt, 0, !((segs (ra w))[ci.1.1]).2.1, by simp only [hseg]⟩
  | .comp f g, offW, offV, ms, hcut, e, he => by
      simp only [passCarried] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨a, ha, h⟩ := mem_passCarried_pos f _ _ _ (fun w hw => hcut w (List.mem_append_left _ hw)) e he
        exact ⟨a, List.mem_append_left _ ha, h⟩
      · obtain ⟨a, ha, h⟩ := mem_passCarried_pos g _ _ _ (fun w hw => hcut w (List.mem_append_right _ hw)) e he
        exact ⟨a, List.mem_append_right _ ha, h⟩
  | .tensor f g, offW, offV, ms, hcut, e, he => by
      simp only [passCarried] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨a, ha, h⟩ := mem_passCarried_pos f _ _ _ (fun w hw => hcut w (List.mem_append_left _ hw)) e he
        exact ⟨a, List.mem_append_left _ ha, h⟩
      · obtain ⟨a, ha, h⟩ := mem_passCarried_pos g _ _ _ (fun w hw => hcut w (List.mem_append_right _ hw)) e he
        exact ⟨a, List.mem_append_right _ ha, h⟩

end Positions

/-- The variables of an occurrence on its words: those of its input, its selection and those of its output. -/
theorem nVars_occExpr {n : ℕ} {S : CouponSignature n} (k : Fin S.coupons) :
    nVars (occExpr k) = (S.input k).length + (1 + (S.output k).length) := by
  simp only [occExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons, List.length_nil]

/-! ## The vertices of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A segment of a port of the respelled terminal state reads a letter labelled by its node** (Lemma 14.34): it is a
leaf occurrence of the word of its ribbon. -/
theorem segLetter_portSegs_route (p : MacroState) (q' : ℕ × Bool) {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (routeDeco X p).portSegs (respellState p) q') :
    ∃ σ : ℕ × Bool × Bool × ℕ, ∃ y,
      σ.1 = s.1 ∧ SegLetter ((routeDeco X p).prog (respellState p)) (respellState p) σ y := by
  rw [CutGraph.routeDeco_eq_termDeco X] at hs
  obtain ⟨x, hx, hsx⟩ := CutGraph.mem_portSegs_terminal hs
  obtain ⟨extra, he⟩ := prog_eq_ribbonProgram_append (fun _ => routeRecipeDatum X p) (respellState p)
  have he' : (routeDeco X p).prog (respellState p) = ribbonProgram (respellState p) ++ extra := he
  change x ∈ ((routeDeco X p).prog (respellState p)).occs (wrapperAddr (respellState p) q'.1) at hx
  rw [he', DecoProgram.occs_append _ _ _ (wrapperAddr_lt (respellState p) q'.1)] at hx
  have h := forall₂_segLetter_ribbon (respellState p) extra q'.1
  have hmem : (x.1, x.2, x.2, 0) ∈
      occSegs (ribbonProgram (respellState p)) (wrapperAddr (respellState p) q'.1) (fun _ => 0) := by
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
    exact List.mem_mapIdx.mpr ⟨i, hi, by rw [hxi]⟩
  obtain ⟨y, -, hy⟩ := CutGraph.exists_of_forall₂_mem h hmem
  refine ⟨(x.1, x.2, x.2, 0), y, hsx.symm, ?_⟩
  rw [he']
  exact hy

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
/-- **Every owner of the respelled terminal state has the facts of its typing starts**
(Lemmas 14.23, 14.24, 14.34 and 14.37): its words, segments and labelling are those of the terminal datum, its tables
have the shapes of the route, its occurrences read the empty word and carry old letters, and its cuts are cuts of its
circles. -/
theorem ownerMarkFacts_route {vi : ℕ} (hvi : vi < (respellState p).1.2.2.length) {r : Recipe}
    (hr : (CutGraph.vertexAt (respellState p) vi).1 = .inr r) :
    OwnerMarkFacts (routeTableSide X).NT (routeDeco X p) (respellState p) (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) (routeRail X) vi r := by
  have hvm := CutGraph.vertexAt_mem (respellState p) hvi
  have hwf := hT.wellFormed.recipes
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hS := (CutGraph.baseFacts_route X hT hprobes typed hlabels hLC).segs
  have hown : (ownerAddresses (respellState p).1.2.2).Nodup := respellState_addresses_nodup p hwf
  obtain ⟨hW, hsrc, -⟩ := hL.owners _ hvm r hr
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  obtain ⟨-, hRF, hAt, hDir⟩ := ownerSegsReaders_route X hT hprobes typed hlabels hLC
    (routeOccTarget_offRail X hT hprobes typed hlabels hs) (fun _ _ _ _ _ _ => none) _ hvm r hr
  refine ⟨addresses_nodup_of_owners hown hvm hr, ?_, ⟨_, _, _, _, hW, hAt⟩, hsrc,
    fun a ha σ hσ => len_of_segWidth _ _ hws (hRF.one a ha σ hσ), hRF,
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _,
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _, hDir, ?_⟩
  · -- the occurrences read the empty word
    intro c hc hl
    rw [routeDeco_word X hvm hr (recipeTriples_addresses r c hc).1]
    exact hs.occEmpty_respell hwf _ hvm r hr c hc hl
  · -- the cuts are cuts of the circles
    intro w hw c hc
    exact (circleCutAt_iff _ _ _ hown hvm hr hw).mpr
      (circleCut_of_cutsAt (routeRail X) (routeTableSide X).NT hS hvm hr hw hc)

include hT hprobes typed hlabels hLC in
/-- **Every coupon node of the respelled terminal state has the facts of its typing starts**
(Lemma 14.34): its port segments are of one letter, one per place, leaving where the drawing directs out of the node
(`startsFacts_route`); it is an occurrence of empty input on the word of its row (`routeDeco_couponNodes`), whose
variables lie beyond the places of the row. -/
theorem couponMarkFacts_route {K : Type} [Field K] [StarRing K] (T' : ReplayTable K) {vi : ℕ}
    (hvi : vi < (respellState p).1.2.2.length) {l : ℕ} (hl : (CutGraph.vertexAt (respellState p) vi).1 = .inl l) :
    CouponMarkFacts (routeTableSide X).NT T' (routeDeco X p) (respellState p) vi l := by
  have hSF := CutGraph.startsFacts_route X hT hprobes typed hlabels hLC
  have hvm := CutGraph.vertexAt_mem (respellState p) hvi
  have hport : ∀ k (hk : k < (CutGraph.vertexAt (respellState p) vi).2.length),
      CutGraph.portOf (respellState p) vi k = (CutGraph.vertexAt (respellState p) vi).2[k] := fun k hk =>
    List.getD_eq_getElem _ _ hk
  refine ⟨fun q' hq' s hs => ?_, fun k hk => hSF.len vi hvi k hk, fun k hk i hi => hSF.dir vi hvi k hk i hi,
    fun hL => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
    rw [← hport k hk] at hs
    exact hSF.unit vi hvi k hk s hs
  · obtain ⟨-, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed _ hvm l hl
    have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
    have hrow := rowWord_drawing_at hT'.wellFormed (fun e he => routeDeco_ribbonWord X p hT'.history he) hvm
    have hne : nodeExpr (routeTableSide X).NT T' (respellState p).1.1 ((routeDeco X p).words (respellState p))
        ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).raOf (respellState p))
        (CutGraph.vertexAt (respellState p) vi) = occExpr k := by
      unfold nodeExpr
      rw [hl]
      simp [hL, hk]
    have hrow' : rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
        (CutGraph.vertexAt (respellState p) vi).2 =
          (CutGraph.vertexAt (respellState p) vi).2.flatMap (portWord (macroWord (respellState p).1)) := hrow
    have hsum : ((CutGraph.vertexAt (respellState p) vi).2.map fun q' =>
        ((routeDeco X p).portSegs (respellState p) q').length) =
        (CutGraph.vertexAt (respellState p) vi).2.map fun q' =>
          (portWord (macroWord (respellState p).1) q').length := by
      refine List.map_congr_left fun q' hq' => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
      rw [← hport k hk, hSF.len vi hvi k hk, hport k hk]
      unfold portWord CutGraph.portLen
      split_ifs <;> simp [length_dualWord]
    have hlen : ((CutGraph.vertexAt (respellState p) vi).2.flatMap ((routeDeco X p).portSegs (respellState p))).length =
        (rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          (CutGraph.vertexAt (respellState p) vi).2).length := by
      rw [hrow', List.length_flatMap, List.length_flatMap, hsum]
    have hin' : ((routeTableSide X).C.datum (routeTableSide X).f (routeTableSide X).conj).signature.input k = [] :=
      hin
    have hout' : (((routeTableSide X).C.datum (routeTableSide X).f (routeTableSide X).conj).signature.output k).length =
        (rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
          (CutGraph.vertexAt (respellState p) vi).2).length := by
      have h := congrArg List.length hout
      rw [List.length_map] at h
      exact h
    rw [hne, nVars_occExpr, hin', hout', List.length_nil, hlen]
    omega

include hT hprobes typed hlabels hLC in
/-- **The carried positions of a vertex of the respelled terminal state read letters labelled by the nodes of their
segments** (Lemma 14.34): at a coupon node the leaf occurrences of the words of its ports, at an owner the segments of
its recipe words, whose cuts lie on its cap words. -/
theorem ownLabel_route {vi : ℕ} (hvi : vi < (respellState p).1.2.2.length) :
    ∀ e ∈ ownCarriedOf (routeTableSide X).NT (routeDeco X p) (respellState p)
        (CutGraph.vertexAt (respellState p) vi),
      posLabel ((routeDeco X p).prog (respellState p)) e.2.1 = ownLabel (respellState p) e.2.1 := by
  intro e he
  have hS := (CutGraph.baseFacts_route X hT hprobes typed hlabels hLC).segs
  have hvm := CutGraph.vertexAt_mem (respellState p) hvi
  cases hv : (CutGraph.vertexAt (respellState p) vi).1 with
  | inl l =>
      have he' : e ∈ carriedAt ((routeDeco X p).prog (respellState p)) 1
          ((CutGraph.vertexAt (respellState p) vi).2.flatMap
            (portSegsAt ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).addrOf (respellState p))))
          (nodePortsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt
            (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
              (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
            (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
              (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf) ((routeDeco X p).resetFlags
                  (routeTableSide X).NT)
            (respellState p) (CutGraph.vertexAt (respellState p) vi)).flatten := by
        unfold ownCarriedOf at he
        rw [hv] at he
        exact he
      obtain ⟨j, hj, i, hpos⟩ := CutGraph.mem_carriedAt_pos he'
      obtain ⟨q', -, hσ⟩ := List.mem_flatMap.mp (List.getElem_mem hj)
      obtain ⟨σ, y, h1, hy⟩ := segLetter_portSegs_route p q' hσ
      rw [hpos, ← h1]
      exact posLabel_eq_ownLabel hy i _
  | inr r =>
      have he' : e ∈ passCarried (routeTableSide X).NT ((routeDeco X p).words (respellState p))
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
          ((routeDeco X p).segsAt (respellState p))
          (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p)
            (CutGraph.vertexAt (respellState p) vi))
          (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
            (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p)
            (CutGraph.vertexAt (respellState p) vi)) ((routeDeco X p).prog (respellState p)) r 0 0 [] := by
        unfold ownCarriedOf at he
        rw [hv] at he
        exact he
      have hcut : ∀ w ∈ r.addresses, ∀ c ∈ (routeDeco X p).cutsAt (respellState p) w,
          c.1 < ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) w)).length := by
        intro w hw c hc
        have hcc := circleCut_of_cutsAt (routeRail X) (routeTableSide X).NT hS hvm hv hw hc
        have hlt := ((Expr.mem_capLetters _ _).mp ((Expr.mem_circleCutsOf _ _ _ _).mp hcc).1).2.1
        rw [(CutGraph.segLetter_route hS hvi hv hw).length_eq]
        exact hlt
      obtain ⟨a, ha, σ, hσ, i, b, hpos⟩ := mem_passCarried_pos r 0 0 [] hcut e he'
      obtain ⟨y, -, hy⟩ := CutGraph.exists_of_forall₂_mem (CutGraph.segLetter_route hS hvi hv ha) hσ
      rw [hpos]
      exact posLabel_eq_ownLabel hy i b

/-- **The letter piece of a read of the respelled state carries the label of the place of its start**
(`pieceLabel_startPieces`). -/
theorem readLabel_route (p : MacroState) (v : MacroVertex) :
    ∀ st ∈ readStartsOf (routeDeco X p) (respellState p) v,
      pieceLabel ((routeDeco X p).prog (respellState p)) st = readLabel (respellState p) st ∧
        ∃ y ∈ drawingStarts (respellState p),
          positionLabel (respellState p) y = some (readLabel (respellState p) st) := by
  intro st hst
  have hst' : st ∈ startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p) :=
    (List.mem_filter.mp hst).1
  have hpair : st.1 ∈ labelStarts (respellState p) := (List.of_mem_zip hst').1
  obtain ⟨ℓ, -, hℓ⟩ := labelStarts_label hpair
  have hrl : readLabel (respellState p) st = ℓ := by
    unfold readLabel
    rw [hℓ]
    rfl
  refine ⟨?_, st.1, labelStarts_mem hpair, by rw [hrl, hℓ]⟩
  rw [hrl]
  exact pieceLabel_startPieces (progOf := (routeDeco X p).progOf) (fun p'' => derivedProg_eq _ p'') (respellState p)
    hst' hℓ

include hT hprobes typed hlabels hLC hs in
open Classical in
/-- **The starts that type a vertex of the respelled terminal state of the route are read off the drawing**
(Lemma 14.34, of several starts of a strand one being chosen): with the free legs at which strands start (`legB`),
the cuts of the circles (`cutB`) and a test `keepF` admitting exactly the labels of places of the drawing that no
node starts, the typing starts of every vertex are its carried positions selected by the test at their ends, labelled
by the nodes of their segments, then its reads of the labels `keepF` admits, labelled by the places of their starts. -/
theorem routeTypingMarks_vertex {K : Type} [Field K] [StarRing K]
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K) {legB : CEnd → Bool}
    {cutB : ℕ × ℕ → Bool} {keepF : ℕ × ℕ → Bool}
    (hlegB : ∀ s, legB s = true ↔ CutGraph.LegStart (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p) s)
    (hcutB : ∀ x, cutB x = true ↔ x ∈ circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p))
    (hkeepF : ∀ lab, (∃ y ∈ drawingStarts (respellState p), positionLabel (respellState p) y = some lab) →
      keepF lab = !decide ((routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    {vi : ℕ} (hvi : vi < (respellState p).1.2.2.length) :
    (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p) (respellState p)
        (CutGraph.vertexAt (respellState p) vi)).1 =
      vertexMarksData (ownLabel (respellState p))
        (ownEndTest (couponEndB (routeTableSide X).NT.listOne (respellState p)) legB cutB)
        (readLabel (respellState p)) keepF
        ((CutGraph.decoCarriedOf X' (routeTableSide X).NT T' (routeDeco X p) (respellState p)
          (CutGraph.vertexAt (respellState p) vi)).map Prod.snd)
        (CutGraph.nodeCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) vi)
        (readStartsOf (routeDeco X p) (respellState p) (CutGraph.vertexAt (respellState p) vi)) := by
  have hB0 := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hrow : (CutGraph.vertexAt (respellState p) vi).2.Nodup :=
    (List.nodup_flatMap.mp hB0.ports).1 _ (CutGraph.vertexAt_mem (respellState p) hvi)
  refine typingMarks_vertex (routeTableSide X).NT T' (routeDeco X p) (respellState p) X' hlegB hcutB hB0.segs.nodup hvi
    hrow (fun r hr => ownerMarkFacts_route hT hprobes typed hlabels hLC hs hvi hr)
    (fun l hl => couponMarkFacts_route hT hprobes typed hlabels hLC T' hvi hl)
    (ownLabel_route hT hprobes typed hlabels hLC hvi)
    (fun st hst => (readLabel_route p _ st hst).1) (fun st hst => ?_)
  exact hkeepF _ (readLabel_route p _ st hst).2

end Route

end SymPlGH.Record.Direct
