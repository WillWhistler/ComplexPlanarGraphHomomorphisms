module

public import SymPlGH.Even.Direct.OwnStartsAlign
public import SymPlGH.Even.Direct.OwnStartsTerminal
public import SymPlGH.Even.Direct.Route.RouteStartCover
public import SymPlGH.Even.Direct.TrackCarriedRoute

/-!
# One own start per strand at the route

Lemmas 14.34 and 14.36 (every strand has a chosen start, at an end or at a cut of a circle).

At the respelled terminal state of the route the positions carried by an owner and their member reads are read off
numbers, leaf by leaf (`routeOwnCarriedK`, `route_own_reads_k`), so the label of the start read off a carried position is
the label of the strand of the letter of its member read (`routeOwnLabels`). The selected member reads give the own
start ends of the owner (`routeOwnEnds`): free ends at which strands start and first ends of cuts
(`routeOwnEnds_own`), distinct (`routeOwnEnds_nodup`). The own starts of a coupon node carry the labels of its starting
places (`routeCouponLabels`). Hence the own starts of all nodes carry distinct labels (`routeOwnStarts_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph (MemberRead CEnd)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The source map of the tables of the route. -/
abbrev routeTsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ :=
  letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- The occurrences of the leaves of the owners of the respelled state of the route, from numbers. -/
abbrev routeOccK (p : MacroState) (l s t : ℕ) : Option (ℕ × Bool) :=
  ((routeTableSide X).NT.occOf l
    (((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) s))
    (((routeDeco X p).words (respellState p)).word ((routeDeco X p).raOf (respellState p) t))).map fun k =>
      (((routeRd X).signature.input k).length,
        (decoderLeg (routeTableSide X).NT ((routeDeco X p).words (respellState p)) l
          ((routeDeco X p).raOf (respellState p) t) k).isSome)

/-- The lengths of the words of the respelled state of the route. -/
abbrev routeLen (p : MacroState) (a : ℕ) : ℕ := ((respellState p).1.1.word a).length

/-- The cut letters of the cap words of the respelled state of the route. -/
abbrev routeCutsW (p : MacroState) (w : ℕ) : List ℕ := ((routeDeco X p).cutsAt (respellState p) w).map Prod.fst

/-- A bound on the words of a recipe of the respelled state of the route. -/
abbrev routeBo (p : MacroState) (r : Recipe) : ℕ := (r.addresses.map (routeLen p)).sum

/-- The first outputs of the tables of the route that start strands. -/
abbrev routeHf : ℕ → Bool :=
  headFresh (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (routeChartL (routeTable X (routeTyping X)))

open Classical in
/-- **The test of the own starts at an owner of the respelled state of the route**: at the outside end of a letter
read at its second end, that its inside end is a free leg starting a strand and the letter no cut; at its first end,
that the letter is a cut or its inside end a free leg starting a strand. -/
abbrev routeOwnTest (p : MacroState) : MemberRead → Bool :=
  ownEndTest (fun _ _ _ => false)
    (fun s => decide (LegStart (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (respellState p) s))
    (fun x => decide (x ∈ circleCuts (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (respellState p)))

open Classical in
/-- **The own start end of a selected member read**: the inside end of an output letter, the first end of a cut letter
and the second end of an input letter of a table. -/
def routeOwnEndOf (p : MacroState) : MemberRead → (ℕ × ℕ) × Bool
  | .at (.own x b) _ => (x, !b && !decide (x ∈ circleCuts (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X)
      (respellState p)))
  | _ => ((0, 0), false)

/-- **The own start ends of a node of the respelled state of the route.** -/
def routeOwnEnds (p : MacroState) (v : MacroVertex) : List ((ℕ × ℕ) × Bool) :=
  match v.1 with
  | .inl _ => []
  | .inr r => ((passCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) r).filter
      (routeOwnTest X p)).map (routeOwnEndOf X p)

variable {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
  (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
  (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
  (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
  (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)

include hT hprobes typed hlabels hLC in
/-- **The segments of a recipe word of an owner of the route are its letters with their letter keys.** -/
theorem routeSegs_letterKeys {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {a : ℕ} (ha : a ∈ r.addresses) :
    unitRefs ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)) =
      (List.range (routeLen p a)).map fun i =>
        keyRef (letterKey (routeTableSide X).NT.listOne (routeTsrc X) (respellState p) v r (a, i)) := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have h := derivedSegs_terminal hB0.segs
    (rkTerminal (routeTableSide X).NT.listOne (routeTsrc X) (respellState p))
    (terminalMem (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (routeTableSide X).NT (respellState p))
    (circleCuts (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (respellState p)) (routeTableSide X).NT
    hv hr ha
  refine (congrArg unitRefs h).trans ?_
  simp only [unitRefs, List.map_map, Expr.posWord]
  rfl

include hT hprobes typed hlabels hLC in
/-- **The positions carried by an owner of the route are read off numbers, leaf by leaf** (Lemmas 14.34 and 14.36). -/
theorem routeOwnCarriedK {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    (ownCarriedOf (routeTableSide X).NT (routeDeco X p) (respellState p) v).map Prod.snd =
      (withOffs (fun e => nVars (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
          ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) e)) (leavesOf r) 0).flatMap
        fun eo => leafCarriedK (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel (routeHf X)
          (routeOccK X p) (routeLen p) (routeCutsW X p)
          (letterKey (routeTableSide X).NT.listOne (routeTsrc X) (respellState p) v r) (routeBo p r) eo.1 eo.2 := by
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hfresh : (routeTableSide X).NT.freshFlags = routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _
  have hinF : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  obtain ⟨hW, hsrc, -⟩ := hL.owners v hv r hr
  have hML := memLens_of_creators _ _ _ _ _ _ _ _ (routeEx X) (routeCarry X) ((routeDeco X p).memOf (respellState p) v)
    r 0 0 hW (creatorsAt_decoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
      (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v r hr)
  unfold ownCarriedOf
  rw [hr]
  dsimp only
  rw [passCarried_snd _ _ _ _ _ _ _ _ _ _ r 0 0 [] hW hML (by rw [hsrc]; rfl)
    fun a ha => routeSegs_unit X hT hprobes typed hlabels hLC hv hr ha]
  refine passCarriedS_ownerK _ _ _ _ _ _ _ _ _ _ _ _ _ r (fun e he o => ?_) 0
  have hsub := addresses_of_mem_leavesOf he
  exact passCarriedS_leafK _ _ _ _ _ _ _ _ _ _ _ _ hfresh hinF (fun _ => rfl) (fun _ => rfl) he
    (fun a ha => routeSegs_letterKeys X hT hprobes typed hlabels hLC hv hr (hsub a ha))
    (fun l s t hlst hl1 htl => by
      subst hlst
      exact routeLeaf_inRead X hT hprobes typed hlabels hLC hv hr he hl1 htl)
    (fun _ _ _ _ _ => rfl)
    (fun l s t hlst _ _ => by
      subst hlst
      exact ⟨List.le_sum_of_mem (List.mem_map_of_mem (hsub s (by simp [Expr.addresses]))),
        List.le_sum_of_mem (List.mem_map_of_mem (hsub t (by simp [Expr.addresses])))⟩)
    (fun w hw => by
      subst hw
      exact ⟨rfl, fun cc hcc => routeCut_lt X w hcc⟩) o

include hT hprobes typed hlabels hLC in
/-- **The member reads of the positions carried by an owner of the route are read off numbers, leaf by leaf.** -/
theorem route_own_reads_k {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    passCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) r =
      (leavesOf r).flatMap (leafReadsK (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel
        (routeHf X) (routeOccK X p) (routeLen p) (routeCutsW X p) (routeBo p r)) := by
  have hfresh : (routeTableSide X).NT.freshFlags = routeFreshFlags (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (routeChartL (routeTable X (routeTyping X))) :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_freshFlags _ _ _ _
  have hinF : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  refine passCarriedReads_ownerK _ _ _ _ _ _ _ _ _ (respellState p) r fun e he => ?_
  have hsub := addresses_of_mem_leavesOf he
  exact passCarriedReads_leafK _ _ _ _ _ _ _ _ (respellState p) hfresh hinF (fun _ => rfl) (fun _ => rfl) he
    (fun a ha => routeSegs_length X hT hprobes typed hlabels hLC hv hr (hsub a ha))
    (fun a ha => routeSegs_unit X hT hprobes typed hlabels hLC hv hr (hsub a ha))
    (fun l s t hlst hl1 htl => by
      subst hlst
      exact routeLeaf_inRead X hT hprobes typed hlabels hLC hv hr he hl1 htl)
    (fun _ _ _ _ _ => rfl)
    (fun l s t hlst _ _ => by
      subst hlst
      exact ⟨List.le_sum_of_mem (List.mem_map_of_mem (hsub s (by simp [Expr.addresses]))),
        List.le_sum_of_mem (List.mem_map_of_mem (hsub t (by simp [Expr.addresses])))⟩)
    (fun w hw => by
      subst hw
      rfl)

open Classical in
include hT hprobes typed hlabels hLC in
/-- **The labels of the own starts of an owner of the route are the labels of the strands of its own start ends**
(Lemma 14.34): the position carried with a selected member read is the decorated letter of the key of its
letter. -/
theorem routeOwnLabels (hshp : routeShapes X p) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) :
    (nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v).map Prod.fst =
      (routeOwnEnds X p v).map fun e =>
        startLabel (routeTableSide X).NT.listOne (routeTsrc X) (respellState p) v r e.1 := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  obtain ⟨vi, hvi, hvv⟩ := List.getElem_of_mem hv
  have hva : vertexAt (respellState p) vi = v := by
    rw [← hvv]
    unfold vertexAt
    rw [List.getD_eq_getElem _ _ hvi]
  subst hva
  have hown := ownStarts_owner (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) (respellState p)
    (couponB := fun _ _ _ => false)
    (legB := fun s => decide (LegStart (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (respellState p) s))
    (cutB := fun x => decide (x ∈ circleCuts (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X)
      (respellState p)))
    (fun _ => decide_eq_true_iff) (fun _ => decide_eq_true_iff) hB0.segs.nodup hvi hr
    (ownerMarkFacts_route hT hprobes typed hlabels hLC hshp hvi hr)
  have hM : ownReadsOf (routeTableSide X).NT (routeDeco X p) (respellState p) vi =
      passCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) r := by
    unfold ownReadsOf
    rw [hr]
  rw [hown.1, marksByReads_eq_marksOfData, map_fst_marksOfData, hM]
  have hlen := hown.2.1
  rw [hM] at hlen
  set Cs := (ownCarriedOf (routeTableSide X).NT (routeDeco X p) (respellState p) (vertexAt (respellState p) vi)).map
    Prod.snd with hCs
  set Ms := passCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) r with hMs
  have hlenCM : Cs.length = Ms.length := by rw [hCs, List.length_map, hlen]
  have hal : ∀ cm ∈ Cs.zip Ms, AtLetter (letterKey (routeTableSide X).NT.listOne (routeTsrc X) (respellState p)
      (vertexAt (respellState p) vi) r) cm := by
    intro cm hcm
    rw [hCs, routeOwnCarriedK X hT hprobes typed hlabels hLC hv hr, hMs, route_own_reads_k X hT hprobes typed hlabels hLC
      hv hr] at hcm
    exact (ownerK_zip _ _ _ _ _ _ _ _ _ _ _).2 cm hcm
  set g : MemberRead → StrandStart := fun mr => startLabel (routeTableSide X).NT.listOne (routeTsrc X) (respellState p)
    (vertexAt (respellState p) vi) r (routeOwnEndOf X p mr).1 with hg
  have hpos : ∀ cm ∈ Cs.zip Ms, posLabel ((routeDeco X p).prog (respellState p)) cm.1.1 = g cm.2 := by
    intro cm hcm
    obtain ⟨x, b, h2, h11, h12⟩ := hal cm hcm
    have hC : cm.1 ∈ Cs := (List.of_mem_zip hcm).1
    obtain ⟨e, he, hec⟩ := List.mem_map.mp hC
    have hl := ownLabel_route hT hprobes typed hlabels hLC hvi e he
    rw [hec] at hl
    rw [hl, hg, h2]
    simp only [ownLabel, h12, ↓reduceIte, h11, routeOwnEndOf, startLabel]
  rw [List.map_congr_left fun cm hcm => hpos cm (List.mem_of_mem_filter hcm)]
  have e1 : ((Cs.zip Ms).filter fun cm => routeOwnTest X p cm.2).map (fun cm => g cm.2) =
      (Ms.filter (routeOwnTest X p)).map g := by
    calc ((Cs.zip Ms).filter fun cm => routeOwnTest X p cm.2).map (fun cm => g cm.2)
        = ((((Cs.zip Ms).filter fun cm => routeOwnTest X p cm.2).map Prod.snd).map g) := by rw [List.map_map]; rfl
      _ = ((((Cs.zip Ms).map Prod.snd).filter (routeOwnTest X p)).map g) := by rw [List.filter_map]; rfl
      _ = (Ms.filter (routeOwnTest X p)).map g := by rw [List.map_snd_zip (le_of_eq hlenCM.symm)]
  rw [e1]
  unfold routeOwnEnds
  rw [hr]
  dsimp only
  rw [List.map_map]
  rfl

open Classical in
include hT hprobes typed hlabels hLC in
/-- **The own start ends of an owner of the route are free ends at which strands start or first ends of cuts**
(Lemma 14.34). -/
theorem routeOwnEnds_own {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    ∀ e ∈ routeOwnEnds X p v,
      OwnStartEnd (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (respellState p) v r e := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  intro e he
  unfold routeOwnEnds at he
  rw [hr] at he
  obtain ⟨mr, hmr, rfl⟩ := List.mem_map.mp he
  obtain ⟨hmrM, htest⟩ := List.mem_filter.mp hmr
  rw [route_own_reads_k X hT hprobes typed hlabels hLC hv hr] at hmrM
  obtain ⟨e', he', hmr'⟩ := List.mem_flatMap.mp hmrM
  obtain ⟨x, b, rfl, hxa⟩ := leafReadsK_letters _ _ _ _ _ _ _ e' _ hmr'
  have hx : x.1 ∈ r.addresses := addresses_of_mem_leavesOf he' _ hxa
  cases b with
  | true =>
      simp only [routeOwnTest, ownEndTest, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at htest
      left
      simpa [routeOwnEndOf] using freeEnd_of_legStart _ _ _ hB0.segs.nodup hv hr hx htest.1
  | false =>
      simp only [routeOwnTest, ownEndTest, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        at htest
      by_cases hc : x ∈ circleCuts (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (respellState p)
      · right
        refine ⟨?_, by simp [routeOwnEndOf, hc]⟩
        simpa [routeOwnEndOf] using (circleCutAt_iff _ _ _ hB0.segs.nodup hv hr hx).mp hc
      · left
        simpa [routeOwnEndOf, hc] using
          freeEnd_of_legStart _ _ _ hB0.segs.nodup hv hr hx (htest.resolve_left hc)

open Classical in
include hT hprobes typed hlabels hLC in
/-- **The own start ends of an owner of the route are distinct.** -/
theorem routeOwnEnds_nodup {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    (routeOwnEnds X p v).Nodup := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hcuts : (circleCuts (routeTableSide X).NT.listOne (routeTsrc X) (routeRail X) (respellState p)).Nodup :=
    circleCuts_nodup _ _ _ hB0.segs.nodup
  have hcw : ∀ w, (routeCutsW X p w).Nodup := by
    intro w
    show ((derivedCutsAt (fun _ => routeRecipeDatum X p) (respellState p) w).map Prod.fst).Nodup
    rw [map_fst_derivedCutsAt]
    refine (hcuts.filter _).map_on fun a ha b hb hab => Prod.ext ?_ hab
    have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
    have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
    exact h1.trans h2.symm
  have hM : (passCarriedReads (routeTableSide X).NT (routeDeco X p) (respellState p) r).Nodup := by
    rw [route_own_reads_k X hT hprobes typed hlabels hLC hv hr]
    exact ownerReadsK_nodup _ _ _ _ _ _ _ r (owner_nodup hB0.segs hv hr) fun w _ => hcw w
  unfold routeOwnEnds
  rw [hr]
  refine (hM.filter _).map_on fun m1 hm1 m2 hm2 h12 => ?_
  obtain ⟨hm1M, ht1⟩ := List.mem_filter.mp hm1
  obtain ⟨hm2M, ht2⟩ := List.mem_filter.mp hm2
  rw [route_own_reads_k X hT hprobes typed hlabels hLC hv hr] at hm1M hm2M
  obtain ⟨e1, -, h1⟩ := List.mem_flatMap.mp hm1M
  obtain ⟨e2, -, h2⟩ := List.mem_flatMap.mp hm2M
  obtain ⟨x, b, rfl, -⟩ := leafReadsK_letters _ _ _ _ _ _ _ e1 _ h1
  obtain ⟨x', b', rfl, -⟩ := leafReadsK_letters _ _ _ _ _ _ _ e2 _ h2
  simp only [routeOwnEndOf, Prod.mk.injEq] at h12
  obtain ⟨rfl, hb⟩ := h12
  cases b <;> cases b' <;> simp_all [routeOwnTest, ownEndTest]

include hT hprobes typed hlabels hLC in
/-- **The labels of the own starts of a coupon node of the route are those of its starting places**
(Lemma 14.34): none at a node of list `1`; elsewhere its leaving letters. -/
theorem routeCouponLabels {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {l : ℕ} (hl : v.1 = .inl l) :
    ((nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v).map Prod.fst).Sublist
      ((nodeStartsAt (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (routeTsrc X) (respellState p)
        v).filterMap (positionLabel (respellState p))) := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hs := kinds_of_recordNodes (routeTable X (routeTyping X)) hT'.oldNodes v hv l hl
  have hq : ∀ q ∈ v.2, q.1 ∈ (respellState p).1.2.1.map Prod.fst ∧
      (portLabels (respellState p) q).length = (portPlaces (respellState p) q).length :=
    fun q hq => ⟨hB0.segs.wf.ports v hv q hq, portLabels_length_eq hB0.segs (hB0.segs.wf.ports v hv q hq)⟩
  have hc := nodeStartLetters_coupon (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (routeTsrc X)
    (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (fun _ _ _ _ => none) (respellState p) hl hs hq
  obtain ⟨kind, row⟩ := v
  simp only at hl
  subst hl
  cases h1 : (routeTableSide X).NT.listOne l
  · rw [← hc]
    simp only [nodeStartMarksF, h1, Bool.false_eq_true, ↓reduceIte]
    rw [map_fst_couponMarks]
    simp only [ReplayDeco.nodeStartLetters, List.filter_flatMap, List.flatMap_assoc]
    exact List.Sublist.refl _
  · simp [nodeStartMarksF, h1]

include hT hprobes typed hlabels hLC in
/-- **The own starts of the nodes of the respelled terminal state of the route carry distinct labels, all together**
(Lemma 14.34: every strand has one chosen start; Lemma 14.34): the labels of the own starts of a coupon node are
those of its starting places, the labels of the own start ends of an owner are among the labels of its starting places
and its fresh labels, each counted once, the starting places carry distinct labels and the fresh labels are distinct and
fresh. -/
theorem routeOwnStarts_nodup (hshp : routeShapes X p) :
    ((respellState p).1.2.2.flatMap fun v => (nodeStartMarksF (routeTableSide X).NT (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf
      (respellState p) v).map Prod.fst).Nodup := by
  have hB0 := baseFacts_route X hT hprobes typed hlabels hLC
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hLC' := respellState_labelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (routeTsrc X)
    p hT.wellFormed hLC
  have hnodup' := nodeStartPlaces_nodup_of_terminal (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
    (routeTsrc X) hT'.wellFormed hT'.opposite hT'.history
  have hold' : ∀ x ∈ nodeStartPlaces (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne (routeTsrc X)
      (respellState p), OldPlace (routeTable X (routeTyping X)) (respellState p) x :=
    fun x hx => oldPlace_terminal (routeTable X (routeTyping X)) hT' x
      (mem_drawingPositions_of_nodeStartPlaces hB0.segs (routeTable X (routeTyping X)) hx)
  refine nodup_of_subperm_starts _ _ (routeTable X (routeTyping X)) hLC' hnodup' hold' _
    (fun v => ownFresh (routeTableSide X).NT.listOne (routeTsrc X) (respellState p) v (routeOwnEnds X p v))
    (fun v hv => ?_) ?_ ?_
  · rcases hk : v.1 with l | r
    · have hf : ownFresh (routeTableSide X).NT.listOne (routeTsrc X) (respellState p) v (routeOwnEnds X p v) = [] := by
        simp [ownFresh, hk]
      rw [hf, List.append_nil]
      exact (routeCouponLabels X hT hprobes typed hlabels hLC hv hk).subperm
    · rw [routeOwnLabels X hT hprobes typed hlabels hLC hshp hv hk]
      exact ownStart_subperm (routeRail X) hB0.segs (routeTable X (routeTyping X)) hv hk (hB0.once v hv r hk) hLC'
        hnodup' hold' (routeOwnEnds_nodup X hT hprobes typed hlabels hLC hv hk)
        (routeOwnEnds_own X hT hprobes typed hlabels hLC hv hk)
  · exact ownFresh_nodup (routeRail X) hB0.segs hB0.once (routeOwnEnds X p)
      (fun v hv => by
        rcases hk : v.1 with l | r
        · simp [routeOwnEnds, hk]
        · exact routeOwnEnds_nodup X hT hprobes typed hlabels hLC hv hk)
      (fun v hv r hk => routeOwnEnds_own X hT hprobes typed hlabels hLC hv hk)
  · exact fun v hv => ownFresh_freshRibbon (routeRail X) hv
      fun r hk => routeOwnEnds_own X hT hprobes typed hlabels hLC hv hk

end Route

end CutGraph

end SymPlGH.Record.Direct
