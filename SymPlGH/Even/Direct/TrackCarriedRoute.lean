module

public import SymPlGH.Even.Direct.TrackCarriedEq
public import SymPlGH.Even.Direct.NodeStartedMarks
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.Cut.CutStartsSize
public import SymPlGH.Even.Direct.Route.RouteFreshPrograms

/-!
# The positions carried at the nodes of the route and their members as programs

Lemmas 14.24, 14.34 and 14.36. At the respelled terminal state of the route,
with a bound covering the cuts of the circles inside the owners, a program of the strand starts, a program of the tables
of the expressions and a program of the letter keys of the recipe letters, the programs of the carried positions and
their members compute those of the decorated replay of the route (`trackCarriedP_route`, `trackReadsP_route`): the
recipe words of the owners are segmented letter by letter with the letter keys of their letters (`routeSegs_keys`), the
transport reads its old current, the first outputs read at their starts are those of the head labels, the occurrences
are those of the windows, the cuts lie on the words of their caps, and the ports of the coupon nodes are bounded by the
longest listed type of an old label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB sSB tableAddr NodeTablePrograms)
open SymPlGH.Record.Direct.TrackW (ExprTables exprTablesBits winAt spineAt RecipeTablesOK derivedExprTables
  NodeWindowPrograms CouponAgrees)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Lemmas -/

section Lemmas

/-- A coupon leaf of a recipe is a triple of the recipe. -/
theorem coupon_mem_recipeTriples : ∀ {r : Recipe} {l s t : ℕ}, Expr.coupon l s t ∈ leavesOf r →
    (l, s, t) ∈ recipeTriples r
  | .coupon _ _ _, l, s, t, h => by
      rw [show leavesOf (.coupon _ _ _) = [_] from rfl, List.mem_singleton] at h
      cases h
      simp [recipeTriples]
  | .identity _, _, _, _, h => by simp [leavesOf] at h
  | .cup _, _, _, _, h => by simp [leavesOf] at h
  | .cap _, _, _, _, h => by simp [leavesOf] at h
  | .comp f g, l, s, t, h => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, List.mem_append] at h
      simp only [recipeTriples, List.mem_append]
      exact h.elim (fun h => Or.inl (coupon_mem_recipeTriples h)) (fun h => Or.inr (coupon_mem_recipeTriples h))
  | .tensor f g, l, s, t, h => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, List.mem_append] at h
      simp only [recipeTriples, List.mem_append]
      exact h.elim (fun h => Or.inl (coupon_mem_recipeTriples h)) (fun h => Or.inr (coupon_mem_recipeTriples h))

/-- Selecting the entries of a zip at `w` selects the first list. -/
theorem filterMap_zip_fst {β : Type} (w : ℕ) : ∀ (l : List (ℕ × ℕ)) (m : List β), l.length ≤ m.length →
    ((l.zip m).filterMap fun c => if c.1.1 = w then some (c.1.2, c.2) else none).map Prod.fst =
      (l.filter fun x => decide (x.1 = w)).map Prod.snd
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: l, y :: m, h => by
      have ih := filterMap_zip_fst w l m (by simpa using h)
      by_cases hx : x.1 = w
      · simp [List.zip_cons_cons, hx, ih]
      · simp [List.zip_cons_cons, hx, ih]

/-- **The cut letters of a cap word in the decorated replay are the letters of the cuts of the datum at the word.** -/
theorem map_fst_derivedCutsAt (dd : MacroState → RecipeDatum) (p : MacroState) (w : ℕ) :
    (derivedCutsAt dd p w).map Prod.fst = ((dd p).cuts.filter fun x => decide (x.1 = w)).map Prod.snd := by
  unfold derivedCutsAt
  exact filterMap_zip_fst w _ _ (by rw [CompileProg.length_cutStarts])

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The occurrences on the wrapper of a ribbon are its letters**, at a state whose starts are replayed by its
history. -/
theorem length_ribOccs {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (NT : NodeTables R.signature)
    (dd : MacroState → RecipeDatum) {p : MacroState} (hF : SegFacts listOne tsrc p) {e : ℕ}
    (he : e ∈ p.1.2.1.map Prod.fst) : (ribOccs p e).length = (macroWord p.1 e).length := by
  rw [← portSegs_length_ribOccs NT dd p (e, false)]
  show (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) (e, false)).length = _
  rw [length_portSegs_derived, ribbonLen_terminal hF dd he]

end Lemmas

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
  {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
  (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
  (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)

include hT hprobes typed hlabels hLC in
/-- **The segments of a recipe word of an owner of the route are its letters with their letter keys** (Lemma 14.34),
read by a program of the letter keys of the recipe letters. -/
theorem routeSegs_keys
    (hlk : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      ∀ x ∈ r.addresses.flatMap (Expr.posWord (respellState p).1.1),
        lkP.run (respellState p, x) = letterKey (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState p) v r x)
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) :
    unitRefs ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)) =
      (List.range ((respellState p).1.1.word a).length).map fun i => keyRef (lkP.run (respellState p, (a, i))) := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have h := derivedSegs_terminal hB0.segs
    (rkTerminal (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
    (terminalMem (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (routeTableSide X).NT (respellState p))
    (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p)) (routeTableSide X).NT hv hr ha
  refine (congrArg unitRefs h).trans ?_
  simp only [unitRefs, List.map_map, Expr.posWord]
  refine List.map_congr_left fun i hi => ?_
  have hx : (a, i) ∈ r.addresses.flatMap (Expr.posWord (respellState p).1.1) :=
    List.mem_flatMap.mpr ⟨a, ha, by simp [Expr.posWord, List.mem_range.mp hi]⟩
  simp only [Function.comp_apply]
  rw [hlk v hv r hr (a, i) hx]
  rfl

include hT hprobes typed hlabels hLC in
/-- **The segments of a recipe word of an owner of the route are as many as its letters** (Lemma 14.34). -/
theorem routeSegs_length {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) :
    ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
      ((respellState p).1.1.word a).length := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have h := derivedSegs_terminal hB0.segs
    (rkTerminal (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
    (terminalMem (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (routeTableSide X).NT (respellState p))
    (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p)) (routeTableSide X).NT hv hr ha
  refine (congrArg List.length h).trans ?_
  rw [List.length_map, Expr.length_posWord]

include hT hprobes typed hlabels hLC in
/-- **The segments of the recipe words of an owner of the route are one letter each** (Lemma 14.34). -/
theorem routeSegs_unit {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) :
    ∀ σ ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a),
      ((routeDeco X p).prog (respellState p)).len σ.1 = 1 := by
  have hD := routeRecipeDatum_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, ((((routeDeco X p).prog (respellState p)).word a).map Prod.fst =
      ((routeDeco X p).words (respellState p)).word a) := fun a => word_eraseDecorated _ a
  intro σ hσ
  obtain ⟨t', ht'⟩ := hD.recipes.oneLetter v hv r hr a ha σ hσ
  exact len_of_segWidth _ _ hws (segWidth_of_letter (routeDeco X p) (respellState p) ht')

include hT hprobes typed hlabels hLC in
/-- **The transport of an owner of the route reads its old current** (Lemma 14.24): its table reads its input. -/
theorem routeLeaf_inRead {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {l s t : ℕ} (he : Expr.coupon l s t ∈ leavesOf r) (hl1 : (routeTableSide X).NT.listOne l = true)
    (htl : l = (routeTable X (routeTyping X)).transportLabel) :
    (inReadOf (routeTableSide X).NT ((routeDeco X p).words (respellState p)) l
      ((routeDeco X p).raOf (respellState p) s) ((routeDeco X p).raOf (respellState p) t)).isSome := by
  have hfresh : (routeTableSide X).NT.freshFlags = routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _
  have hinF : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  have H := routeOwnerTables_shape X hT hprobes typed hlabels hLC v hv r hr (l, s, t) (coupon_mem_recipeTriples he) hl1
  have hhf : headFresh (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) l = true := by
    rw [htl]
    simp [headFresh, tableSrcAt, lineOut]
  obtain ⟨d, ds, hsp, -⟩ := H.head hhf
  obtain ⟨init, d', hsp', -⟩ := H.last htl
  obtain ⟨ri, hri⟩ := inReadOf_transport ((routeDeco X p).words (respellState p)) (routeEx X)
    (letterCupOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
      ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)))
    (fun _ _ _ => []) hfresh hinF ⟨d, ds, hsp⟩ ⟨init, d', hsp'⟩
  rw [htl]
  exact Option.isSome_iff_exists.mpr ⟨ri, hri⟩

/-- **The cuts of a cap word of the route lie on its letters.** -/
theorem routeCut_lt (w : ℕ) {cc : ℕ × ℕ × ℕ × ℕ}
    (hcc : cc ∈ derivedCutsAt (fun _ => routeRecipeDatum X p) (respellState p) w) :
    cc.1 < ((respellState p).1.1.word w).length := by
  have hcut := derivedCuts_of_mem_cutsAt (dd := fun _ => routeRecipeDatum X p) hcc
  obtain ⟨v', hv', hx⟩ := List.mem_flatMap.mp hcut
  obtain ⟨r', hr', -⟩ := address_of_mem_nodeCircleCuts _ _ _ hx
  unfold nodeCircleCuts at hx
  rw [hr'] at hx
  exact ((Expr.mem_capLetters _ _).mp ((Expr.mem_circleCutsOf _ _ _ _).mp hx).1).2.1

/-- **The words of an occurrence of an owner of the route are below the bound of the windows.** -/
theorem routeOcc_bound {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) {v : MacroVertex}
    (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) {l s t : ℕ}
    (he : Expr.coupon l s t ∈ leavesOf r)
    (hsome : ((routeTableSide X).NT.occOf l (((routeDeco X p).words (respellState p)).word
      ((routeDeco X p).raOf (respellState p) s)) (((routeDeco X p).words (respellState p)).word
        ((routeDeco X p).raOf (respellState p) t))).isSome) :
    ((respellState p).1.1.word s).length ≤ b ∧ ((respellState p).1.1.word t).length ≤ b := by
  obtain ⟨h1, h2⟩ := P.occBound l _ _ (Option.isSome_iff_ne_none.mp hsome)
  have hsub := addresses_of_mem_leavesOf he
  have hs : s ∈ r.addresses := hsub s (by simp [Expr.addresses])
  have ht : t ∈ r.addresses := hsub t (by simp [Expr.addresses])
  rw [← words_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (recipeAddrs_of_owner hv hr hs),
    ← words_derivedRa (fun _ => routeRecipeDatum X p) (respellState p) (recipeAddrs_of_owner hv hr ht)]
  exact ⟨h1, h2⟩

include hT hprobes typed hlabels hLC in
/-- **The program of the carried positions at the route** (Lemmas 14.24, 14.34 and 14.36): at a terminal state of the
route
under the hypotheses of `routeDeco_laws`, with a bound covering the cuts of the circles of the respelled state, a
program of its strand starts, a program of the tables of the expressions of the decorated replay and a program of the
letter keys of the recipe letters, the program computes the positions carried at the nodes of the decorated replay of
the route, without their members. -/
theorem trackCarriedP_route
    (hlk : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      ∀ x ∈ r.addresses.flatMap (Expr.posWord (respellState p).1.1),
        lkP.run (respellState p, x) = letterKey (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState p) v r x)
    {I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)}
    (O : OrbitIdPrograms I) {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : NodeWindowPrograms (routeTableSide X).NT b)
    (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB))
    (etP : Program (List Unit × MacroState) ExprTables circleInB exprTablesBits) (B : List Unit)
    (hB : (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
        (respellState p)).length ≤ B.length)
    (hS : stsP.run (B, respellState p) = labelStarts (respellState p))
    (het : etP.run (B, respellState p) = derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p)) :
    (trackCarriedProgram O P Q lkP (routeHeadLabels (routeTable X (routeTyping X))
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeTable X (routeTyping X)).transportLabel (couponBound X) stsP etP).run (B, respellState p) =
      (List.range (respellState p).1.2.2.length).map fun v =>
        (decoCarriedOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
          (respellState p) (vertexAt (respellState p) v)).map Prod.snd := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hfresh : (routeTableSide X).NT.freshFlags = routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _
  have hinF : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  have hcuts : (circleCutsProgram O).run (B, respellState p) = (routeRecipeDatum X p).cuts :=
    circleCutsProgram_run O (routeRail_dual X) (circleTyped_of_segFacts hB0.segs hB0.once) hB
  have hg := TrackW.derivedExprTables_of (routeTableSide X).NT (fun _ => routeRecipeDatum X p) b (respellState p)
  have hlenC : ∀ a, lenC (runsCtxOf (labelStarts (respellState p)) (respellState p),
      (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p), (routeRecipeDatum X p).cuts)) a =
      ((respellState p).1.1.word a).length := fun a => wordLenT_sCtxOf (respellState p) a
  rw [trackCarriedProgram_run, carCtxProgram_run, hS, het, hcuts]
  refine List.map_congr_left fun v hv => ?_
  refine vertexCarriedT_derived (routeEx X) (routeTable X (routeTyping X)) (fun _ => routeRecipeDatum X p)
    (respellState p) P hb Q lkP _ _ (couponBound X) ?_ (fun v hv => (List.nodup_flatMap.mp hB0.ports).1 v hv) ?_ ?_ ?_
    (List.mem_range.mp hv)
  · intro s hs
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [length_ribOccs (routeTableSide X).NT (fun _ => routeRecipeDatum X p) hB0.segs he]
    exact hlt
  · intro v hv rd
    obtain ⟨kind, row⟩ := v
    cases kind with
    | inl l => exact forall₂_couponMembers _ _ _ row
    | inr r =>
        obtain ⟨hW, hsrc, htgt⟩ := hL.owners _ hv r rfl
        exact forall₂_ownerMembers _ _ _ _ _ _ _ (fun _ _ _ _ _ => none) (routeRail X) _ (routeEx X) (routeCarry X)
          _ _ _ r row hW
          (atomsOK_deco (routeTableSide X).NT ((routeDeco X p).words (respellState p))
            ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
            ((routeDeco X p).segsAt (respellState p)) ((routeDeco X p).memOf (respellState p) (.inr r, row)) _ _
            (fun _ _ _ _ _ => none) _ (routeRail X) ((routeDeco X p).prog (respellState p)) _ _ r 0 0 [] hW
            (creatorsAt_decoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
              (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf
              (respellState p) (.inr r, row) r rfl)
            (hL.threadIn _ hv r rfl) (tablesDeco_true _ _ _ _ _ r) (hL.dual _ hv r rfl))
          hsrc htgt
  · intro v hv l hl q hq
    rw [length_ribOccs (routeTableSide X).NT (fun _ => routeRecipeDatum X p) hB0.segs (hB0.segs.wf.ports v hv q hq)]
    exact portLen_coupon_route X hT typed v hv l hl q hq
  · intro v hv r hr
    have hok : RecipeTablesOK b (derivedDeco (routeTableSide X).NT (fun _ => routeRecipeDatum X p)) (respellState p)
        (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p)) r := by
      have h := TrackW.derivedExprTables_vertexOK (routeTableSide X).NT (fun _ => routeRecipeDatum X p) b
        (respellState p) hv
      unfold TrackW.ExprTables.VertexOK at h
      rw [hr] at h
      exact h
    obtain ⟨hW, hsrc, -⟩ := hL.owners v hv r hr
    refine ownerCarriedT_eq _ _ _ (routeEx X) (routeCarry X) lkP _ _ _ r hW
      (memLens_of_creators _ _ _ _ _ _ _ _ (routeEx X) (routeCarry X) ((routeDeco X p).memOf (respellState p) v) r 0 0
        hW (creatorsAt_decoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
          (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf
          (respellState p) v r hr)) hsrc (fun a ha => routeSegs_unit X hT hprobes typed hlabels hLC hv hr ha) ?_
      fun t ht => nvTokC_eq P hb (derivedDeco (routeTableSide X).NT (fun _ => routeRecipeDatum X p)) (respellState p)
        (runsCtxOf (labelStarts (respellState p)) (respellState p),
          (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p), (routeRecipeDatum X p).cuts))
        hg r hok ht
    intro e he o
    have hsub := addresses_of_mem_leavesOf he
    refine passCarriedS_leafK _ _ _ _ _ _ _ _ _ _ _ _ hfresh hinF (fun _ => rfl)
      (fun l => (headFresh_route (routeTable X (routeTyping X)) _ _ l).symm) he
      (fun a ha => by
        rw [hlenC]
        exact routeSegs_keys X hT hprobes typed hlabels hLC lkP hlk hv hr (hsub a ha))
      (fun l s t hlst hl1 htl => by
        subst hlst
        exact routeLeaf_inRead X hT hprobes typed hlabels hLC hv hr he hl1 htl)
      (fun l s t hlst _ => by
        subst hlst
        exact occKC_eq_of_agrees P hb (derivedDeco (routeTableSide X).NT (fun _ => routeRecipeDatum X p))
          (respellState p) _ hg (recipeTablesOK_leaves hok _ he))
      (fun l s t hlst _ hsome => by
        subst hlst
        rw [hlenC, hlenC]
        exact routeOcc_bound X P hv hr he hsome)
      (fun w hw => by
        subst hw
        refine ⟨map_fst_derivedCutsAt _ _ w, fun cc hcc => ?_⟩
        rw [hlenC]
        exact routeCut_lt X w hcc) o

include hT hprobes typed hlabels hLC in
/-- **The program of the member reads at the route** (Lemmas 14.24, 14.34 and 14.36): as `trackCarriedP_route`, without
the letter keys, the program computes the members read by the positions carried at the nodes of the decorated replay
of the route. -/
theorem trackReadsP_route
    {I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)}
    (O : OrbitIdPrograms I) {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (stsP : Program (List Unit × MacroState) (List StrandStart) circleInB (listBitEncoding sSB))
    (etP : Program (List Unit × MacroState) ExprTables circleInB exprTablesBits) (B : List Unit)
    (hB : (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
        (respellState p)).length ≤ B.length)
    (hS : stsP.run (B, respellState p) = labelStarts (respellState p))
    (het : etP.run (B, respellState p) = derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p)) :
    (trackReadsProgram O P (routeHeadLabels (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeTable X (routeTyping X)).transportLabel (couponBound X) stsP etP).run (B, respellState p) =
      (List.range (respellState p).1.2.2.length).map fun v =>
        nodeCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) v := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hfresh : (routeTableSide X).NT.freshFlags = routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _
  have hinF : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  have hcuts : (circleCutsProgram O).run (B, respellState p) = (routeRecipeDatum X p).cuts :=
    circleCutsProgram_run O (routeRail_dual X) (circleTyped_of_segFacts hB0.segs hB0.once) hB
  have hg := TrackW.derivedExprTables_of (routeTableSide X).NT (fun _ => routeRecipeDatum X p) b (respellState p)
  have hlenC : ∀ a, lenC (runsCtxOf (labelStarts (respellState p)) (respellState p),
      (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p), (routeRecipeDatum X p).cuts)) a =
      ((respellState p).1.1.word a).length := fun a => wordLenT_sCtxOf (respellState p) a
  rw [trackReadsProgram_run, carCtxProgram_run, hS, het, hcuts]
  refine List.map_congr_left fun v hv => ?_
  refine vertexReadsT_derived (fun _ => routeRecipeDatum X p) (respellState p) _ _ (couponBound X) ?_
    (fun v hv l hl q hq => portLen_coupon_route X hT typed v hv l hl q hq) ?_ (List.mem_range.mp hv)
  · intro s hs
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [length_ribOccs (routeTableSide X).NT (fun _ => routeRecipeDatum X p) hB0.segs he]
    exact hlt
  · intro v hv r hr
    have hok : RecipeTablesOK b (derivedDeco (routeTableSide X).NT (fun _ => routeRecipeDatum X p)) (respellState p)
        (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p)) r := by
      have h := TrackW.derivedExprTables_vertexOK (routeTableSide X).NT (fun _ => routeRecipeDatum X p) b
        (respellState p) hv
      unfold TrackW.ExprTables.VertexOK at h
      rw [hr] at h
      exact h
    refine ownerReadsT_eq _ _ (derivedDeco (routeTableSide X).NT (fun _ => routeRecipeDatum X p)) (respellState p) _ r
      fun e he => ?_
    have hsub := addresses_of_mem_leavesOf he
    exact passCarriedReads_leafK _ _ _ _ _ _ _ _ (respellState p) hfresh hinF (fun _ => rfl)
      (fun l => (headFresh_route (routeTable X (routeTyping X)) _ _ l).symm) he
      (fun a ha => by
        rw [hlenC]
        exact routeSegs_length X hT hprobes typed hlabels hLC hv hr (hsub a ha))
      (fun a ha => routeSegs_unit X hT hprobes typed hlabels hLC hv hr (hsub a ha))
      (fun l s t hlst hl1 htl => by
        subst hlst
        exact routeLeaf_inRead X hT hprobes typed hlabels hLC hv hr he hl1 htl)
      (fun l s t hlst _ => by
        subst hlst
        exact occKC_eq_of_agrees P hb (derivedDeco (routeTableSide X).NT (fun _ => routeRecipeDatum X p))
          (respellState p) _ hg (recipeTablesOK_leaves hok _ he))
      (fun l s t hlst _ hsome => by
        subst hlst
        rw [hlenC, hlenC]
        exact routeOcc_bound X P hv hr he hsome)
      (fun w hw => by
        subst hw
        exact map_fst_derivedCutsAt (fun _ => routeRecipeDatum X p) (respellState p) w)

end Route

end CutGraph

end SymPlGH.Record.Direct
