module

public import SymPlGH.Even.Direct.OwnerStartEndsGroup
public import SymPlGH.Even.Direct.TerminalAssembly
public import SymPlGH.Even.Direct.Route.RouteOwnerTIn
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions
public import SymPlGH.Even.Direct.Route.RouteNodesLive
public import SymPlGH.Even.Direct.OwnerStartReaders
public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.RecipeAnchorsShape
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.Notation

/-!
# The own starts of an owner of the route carry the unit, in any group

Section 14 (every strand of the expansion has a chosen start, at an end or at a cut of a circle, with a variable
`x_tau`), Lemma 14.24, read at the typed datum (Section 13).

At a terminal state the values of the owners are values of the terms (`AccSame`), so the members of the terminal
datum hold their laws at every value of the leaves and the frames in every group: the members threaded to the atoms
are those of their segments (`threadInG_terminal`), an occurrence starts the strands of its leaving outputs
(`occFreshG_terminal`), a table those of its leaving outputs without a source (`tableFreshG_terminal`), and a cut its
circle, off the rails (`cutsG_terminal`). At the route the read input of a table is the current argument of a transport
(`routeInputUnitG`), and a fresh output of a table is its first output without a source (`routeTableFreshG`). So every
carried position of an owner of the route at a start variable of its recipe has the unit as member, in every group
(`routeOwner_startOne`), the premise `hone` of `routeOwner_starts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The laws of the terminal members in a group -/

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p) (G : Type) [Group G]

set_option hygiene false in
local notation "𝔻" => derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p

include hF

/-- **The members threaded to the atoms of every owner recipe are the members of their segments, in a group `G`**
(as `threadIn_terminal`, Section 14). -/
theorem threadInG_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      DecoThreadInG G NT ((𝔻).words p) ((𝔻).raOf p) ((𝔻).cutsAt p) ((𝔻).segsAt p) ((𝔻).memOf p v)
        (cwDecoOf NT (𝔻).progOf (𝔻).addrOf (𝔻).raOf (𝔻).cutsAt (𝔻).segsAt (𝔻).memOf p v)
        (cvDecoOf NT (𝔻).progOf (𝔻).addrOf (𝔻).raOf (𝔻).cutsAt (𝔻).segsAt (𝔻).memOf p v) rail r 0 0 [] := by
  intro v hv r hr
  have hnd := owner_nodup hF hv hr
  simp only [cwDecoOf, cvDecoOf, hr]
  refine decoThreadIn_of_atomsIn_group G NT _ _ _ _ _ _ _ rail p.1.1 _ r 0 0 []
    (atomsIn_terminal hF X carries hC hv hr (hOnce v hv r hr)) (fun c hc hl => ?_) (fun w hw => ?_)
  · -- a table: the values of its source letters are the members of their table pieces
    have ha := (recipeTriples_addresses r c hc).1
    refine ⟨by rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord],
      fun k hk => ?_⟩
    have hx : (c.2.1, k) ∈ Expr.positions p.1.1 r :=
      List.mem_flatMap.mpr ⟨_, ha, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hk⟩⟩
    have hm := memOf_getD (rail := rail) (NT := NT) hF hv hr hx
    simp only at hm
    rw [hm]
    have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r (c.2.1, k) := fun h =>
      (Expr.coupon_not_capAddrs r hnd c hc).1 h.1
    exact ownerVal_piece hF hv hr (hOnce v hv r hr) _ hnc Expr.pieceRep_spec false false
  · -- a read cap: the word half reads the members of its segments, the dual half off the cuts
    have hwa : w ∈ r.addresses := Expr.capAddrs_sub r w hw
    have hseg := segsAt_terminal (rail := rail) (NT := NT) hF hv hr hwa
    refine ⟨by rw [hseg, List.length_map, Expr.length_posWord], fun i hi hrail => ?_⟩
    have hx : (w, i) ∈ Expr.positions p.1.1 r :=
      List.mem_flatMap.mpr ⟨_, hwa, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hi⟩⟩
    have hcap := memOf_cap (rail := rail) (NT := NT) hF hv hr hx hw
    simp only at hcap
    refine ⟨by rw [hcap]; exact AccSame.refl _, fun hcut => ?_⟩
    have hs : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).getD i (0, false, false, 0) ∈
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w) := by
      rw [List.getD_eq_getElem _ _ (by rw [hseg, List.length_map, Expr.length_posWord]; exact hi)]
      exact List.getElem_mem _
    rw [memOf_dual (rail := rail) hF hv hr hwa hs v, hcap]
    -- the letter is off the rails and off the cuts
    have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r (w, i) := by
      rintro ⟨-, hcc | hrl⟩
      · have hmem : (w, i) ∈ (terminalDatum listOne tsrc rail NT p).cuts :=
          (circleCutAt_iff listOne tsrc rail (p := p) hF.nodup hv hr hwa).mpr hcc
        exact hcut (mem_derivedCutsAt (fun _ => terminalDatum listOne tsrc rail NT p) p hmem)
      · have hlet : List.Forall₂
            (SegLetter (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p) p)
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)) (p.1.1.word w) := by
          have h := segLetter_terminalSegs hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
            (circleCuts listOne tsrc rail p) hv hr hwa
          show List.Forall₂ _ (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p
            (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p w)) _
          rw [derivedSegs_derivedRa_eq_segs NT _ p (recipeAddrs_of_owner hv hr hwa) h.length_eq]
          exact h
        have hi1 : i < ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).length := by
          rw [hlet.length_eq]; exact hi
        have hσ := hlet.get hi1 (by rw [← hlet.length_eq]; exact hi1)
        simp only [List.get_eq_getElem, SegLetter] at hσ
        have hpw : (decoWordAt (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p)
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].1
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].2.1).map Prod.fst =
            portWordAt ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
              (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
                ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].1,
              !((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
                ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].2.1) :=
          map_fst_decoWordAt _ _ (fun a => word_eraseDecorated _ a) _ _
        rw [hσ] at hpw
        have hr0 := hrail (Expr.letterOf p.1.1 (w, i)) (by
          rw [List.getD_eq_getElem _ _ hi1, ← hpw]
          simp [Expr.letterOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        rw [hr0] at hrl
        exact Bool.false_ne_true hrl
    exact ownerVal_letter hF hv hr (hOnce v hv r hr) _ hnc true false

/-- **An occurrence starts the strands of its leaving outputs, in a group `G`** (as `occFresh_terminal`, Section 14):
their members are the unit. -/
theorem occFreshG_terminal (hNT : NT.listOne = listOne)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, NT.listOne c.1 = false →
      ∀ s ∈ (𝔻).segsAt p ((𝔻).raOf p c.2.2), s.2.2.1 = true →
        ∀ leaf fr : ℕ → G, ((𝔻).memOf p v s).eval leaf fr = 1 := by
  intro v hv r hr c hc hl s hs hdir leaf fr
  have ht := (recipeTriples_addresses r c hc).2
  rw [memOf_terminal (rail := rail) hF hv hr ht hs v, terminalMem_eq hF hv hr]
  rw [segsAt_terminal (rail := rail) hF hv hr ht] at hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hx1, hx2⟩ := (Expr.mem_posWord p.1.1).mp hx
  have hl' : listOne c.1 = false := by rw [← hNT]; exact hl
  have hdir' : (Expr.labOf (ownerLab listOne tsrc p v) x).2.2 = true := by
    rw [← letterKey_dir p v r x]
    exact hdir
  have hFS : Expr.FreeStart p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r x :=
    ⟨c, hc, hx1, hx1 ▸ hx2, hdir', by simp [Expr.joinPartner, hl']⟩
  rw [rankPiece_rkTerminal hF hv hr (hx1 ▸ ht)]
  exact ownerVal_freeStart hF hv hr (hOnce v hv r hr) hc hx1 hFS _ _ _ _ _ leaf fr

/-- **A table starts the strands of its leaving outputs without a source, in a group `G`** (as
`tableFresh_terminal`, Section 14): an output letter of a table of list `1` with no source letter, leaving the
table, has the unit as member. -/
theorem tableFreshG_terminal (hNT : NT.listOne = listOne)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      ∀ j σ, ((𝔻).segsAt p ((𝔻).raOf p c.2.2))[j]? = some σ →
        tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j = none → σ.2.2.1 = true →
          ∀ leaf fr : ℕ → G, ((𝔻).memOf p v σ).eval leaf fr = 1 := by
  intro v hv r hr c hc hl j σ hj hnone hdir leaf fr
  have ht := (recipeTriples_addresses r c hc).2
  have hl' : listOne c.1 = true := by rw [← hNT]; exact hl
  have hseg := segsAt_terminal (rail := rail) (NT := NT) hF hv hr ht
  have hjs : j < ((𝔻).segsAt p ((𝔻).raOf p c.2.2)).length := (List.getElem?_eq_some_iff.mp hj).1
  have hjl : j < (p.1.1.word c.2.2).length := by
    rw [hseg, List.length_map, Expr.length_posWord] at hjs
    exact hjs
  obtain rfl : σ = ((𝔻).segsAt p ((𝔻).raOf p c.2.2)).getD j (0, false, false, 0) := by
    rw [List.getD_eq_getElem?_getD, hj]
    rfl
  have hmem : ((𝔻).segsAt p ((𝔻).raOf p c.2.2)).getD j (0, false, false, 0) ∈ (𝔻).segsAt p ((𝔻).raOf p c.2.2) := by
    rw [List.getD_eq_getElem _ _ hjs]
    exact List.getElem_mem _
  rw [memOf_terminal (rail := rail) hF hv hr ht hmem v, terminalMem_eq hF hv hr]
  rw [hseg, getD_map_posWord _ _ _ _ hjl] at hdir ⊢
  have hdir' : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.2, j)).2.2 = true := by
    rw [← letterKey_dir p v r (c.2.2, j)]
    exact hdir
  have hFS : Expr.FreeStart p.1.1 listOne tsrc (ownerLab listOne tsrc p v) r (c.2.2, j) :=
    ⟨c, hc, rfl, hjl, hdir', by simp [Expr.joinPartner, hl', hjl, hnone]⟩
  rw [rankPiece_rkTerminal hF hv hr (x := (c.2.2, j)) ht]
  exact ownerVal_freeStart hF hv hr (hOnce v hv r hr) hc rfl hFS _ _ _ _ _ leaf fr

/-- **A cut starts its circle at the unit, off the rails, in a group `G`** (as `cutFresh_terminal`, Section 14): when
the rails are closed under the dual, the letters of the dual of the segment of a cut letter are off the rails and its
member is the unit. -/
theorem cutsG_terminal (hraildual : ∀ a, rail (dualLetter a) = rail a) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses, ∀ c ∈ (𝔻).cutsAt p w,
      (∀ x ∈ portWordAt ((𝔻).words p) ((((𝔻).segsAt p ((𝔻).raOf p w)).getD c.1 (0, false, false, 0)).1,
        !(((𝔻).segsAt p ((𝔻).raOf p w)).getD c.1 (0, false, false, 0)).2.1), rail x = false) ∧
      ∀ leaf fr : ℕ → G, ((𝔻).memOf p v (((𝔻).segsAt p ((𝔻).raOf p w)).getD c.1 (0, false, false, 0))).eval
        leaf fr = 1 := by
  intro v hv r hr w hw c hc
  have hcc := circleCut_of_cutsAt rail NT hF hv hr hw hc
  obtain ⟨hL, -, -⟩ := ownerLab_spec hF hv hr
  have hone := memOf_cutLetter_one rail NT hF hv hr hw hcc fun y hy =>
    rail_linked_circleCut rail hL (hF.words v hv r hr).1 (hF.tables v hv r hr) hraildual hcc hy
  refine ⟨fun x hx => ?_, fun leaf fr => by rw [hone]; rfl⟩
  obtain ⟨hcap, -, -⟩ := (Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hcc
  obtain ⟨-, hi, hrl⟩ := (Expr.mem_capLetters p.1.1 rail).mp hcap
  simp only at hi hrl
  have hlet : List.Forall₂
      (SegLetter (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p) p)
      ((𝔻).segsAt p ((𝔻).raOf p w)) (p.1.1.word w) := by
    have h := segLetter_terminalSegs hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
      (circleCuts listOne tsrc rail p) hv hr hw
    show List.Forall₂ _ (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p w)) _
    rw [derivedSegs_derivedRa_eq_segs NT _ p (recipeAddrs_of_owner hv hr hw) h.length_eq]
    exact h
  have hi1 : c.1 < ((𝔻).segsAt p ((𝔻).raOf p w)).length := by
    rw [hlet.length_eq]; exact hi
  have hσ := hlet.get hi1 (by rw [← hlet.length_eq]; exact hi1)
  simp only [List.get_eq_getElem, SegLetter] at hσ
  have hpw : (decoWordAt (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p)
      ((𝔻).segsAt p ((𝔻).raOf p w))[c.1].1 ((𝔻).segsAt p ((𝔻).raOf p w))[c.1].2.1).map Prod.fst =
      portWordAt ((𝔻).words p) (((𝔻).segsAt p ((𝔻).raOf p w))[c.1].1,
        !((𝔻).segsAt p ((𝔻).raOf p w))[c.1].2.1) :=
    map_fst_decoWordAt _ _ (fun a => word_eraseDecorated _ a) _ _
  rw [hσ] at hpw
  rw [List.getD_eq_getElem _ _ hi1, ← hpw] at hx
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
  rw [hx]
  simpa [Expr.letterOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hrl

end Terminal

/-! ## The own starts of the owners of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (G : Type) [Group G]

open scoped Notation.𝒦 Notation.𝔭 Notation.𝓷𝓽 Notation.𝒲 Notation.calP Notation.𝓢 Notation.𝓡𝓐 Notation.𝓒 Notation.𝒸𝓌
  Notation.𝒸𝓋 Notation.𝒫ℛ

/-- **The read input segments of the tables of the owners of the route start their strands at the unit, in a group
`G`** (as `routeDeco_inputUnit`, Lemma 14.24): the read input of a table of list `1` is the current
argument of a transport, its last input letter, which no output continues. -/
theorem routeInputUnitG {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → G, ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1 := by
  intro v hv r hr c hc hl j s hjs hfr hd leaf fr
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hIn : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  have hjl : j < ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).length :=
    (List.getElem?_eq_some_iff.mp hjs).1
  rw [CutGraph.segInFresh_route _ _ hIn _ _ _ _ hjl] at hfr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨htl, hjn⟩ := hfr
  have hsegS := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hB.segs hv hr hs
  have hsegT := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hB.segs hv hr ht
  have hlenS : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).length =
      ((respellState p).1.1.word c.2.1).length := by
    have h := congrArg List.length hsegS
    rw [List.length_map, Expr.length_posWord] at h
    exact h
  have hlenT : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length =
      ((respellState p).1.1.word c.2.2).length := by
    have h := congrArg List.length hsegT
    rw [List.length_map, Expr.length_posWord] at h
    exact h
  have hj : j < ((respellState p).1.1.word c.2.1).length := by rw [← hlenS]; exact hjl
  -- the transport keeps the length of its words
  have heq : ((respellState p).1.1.word c.2.2).length = ((respellState p).1.1.word c.2.1).length := by
    obtain ⟨Xs, μ, ν, h1, h2⟩ := hL.transports v hv r hr c hc htl
    rw [← hlenS, ← hlenT, h1, h2]
    simp
  have hfree : ∀ i < ((respellState p).1.1.word c.2.2).length,
      letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) c.1
        ((respellState p).1.1.word c.2.1).length ((respellState p).1.1.word c.2.2).length i ≠ some j := by
    intro i hi h
    simp only [letterSrcAt, tableSrcAt, htl, ↓reduceIte] at h
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · simp [h0] at h
    · have h0' : i ≠ 0 := by omega
      simp only [h0', ↓reduceIte, Option.some.injEq] at h
      omega
  have hnone := Expr.joinPartner_coupon_input (respellState p).1.1 (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) hl
    (x := (c.2.1, j)) rfl hj hfree
  have hsj : s = ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).getD j
      (0, false, false, 0) := by
    rw [List.getD_eq_getElem?_getD, hjs]
    rfl
  have hmem : s ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1) :=
    List.mem_of_getElem? hjs
  rw [show (routeDeco X p).memOf (respellState p) v s = _ from
    memOf_terminal (rail := routeRail X) hB.segs hv hr hs hmem v, terminalMem_eq hB.segs hv hr]
  rw [hsj, show (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1) = _ from hsegS,
    getD_map_posWord _ _ _ _ hj] at hd ⊢
  have hdir : (Expr.labOf (ownerLab (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) v)
      (c.2.1, j)).2.2 = false := by
    rw [← letterKey_dir (respellState p) v r (c.2.1, j)]
    exact hd
  rw [rankPiece_rkTerminal hB.segs hv hr (x := (c.2.1, j)) hs]
  exact ownerVal_inStart hB.segs hv hr (hB.once v hv r hr) hc hdir hnone _ _ _ _ _ leaf fr

/-- **The fresh outputs of the tables of the owners of the route start their strands at the unit, in a group `G`**
(Lemma 14.34): a fresh output segment of a table of list `1` is its first one, whose letter has no source letter when
the first output of the table is read; leaving the table, its member is the unit. -/
theorem routeTableFreshG {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (𝔭).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, (𝓷𝓽).listOne c.1 = true → ∀ j σ,
      (𝓢 (𝓡𝓐 c.2.2))[j]? = some σ → segFresh 𝓷𝓽 𝓢 c.1 (𝓡𝓐 c.2.1) (𝓡𝓐 c.2.2) j = true → σ.2.2.1 = true →
        ∀ leaf fr : ℕ → G, ((routeDeco X p).memOf 𝔭 v σ).eval leaf fr = 1 := by
  intro v hv r hr c hc hl j σ hj hfr hdir leaf fr
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have ht := (recipeTriples_addresses r c hc).2
  have hjl : j < (𝓢 (𝓡𝓐 c.2.2)).length := (List.getElem?_eq_some_iff.mp hj).1
  rw [CutGraph.segFresh_route 𝓷𝓽 𝓢 hB.coupons.fresh c.1 _ _ j hjl] at hfr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨rfl, hhead⟩ := hfr
  have hlenT : (𝓢 (𝓡𝓐 c.2.2)).length = ((𝔭).1.1.word c.2.2).length := by
    have h := congrArg List.length (segsAt_terminal (rail := routeRail X) (NT := 𝓷𝓽) hB.segs hv hr ht)
    rw [List.length_map, Expr.length_posWord] at h
    exact h
  have hnt : 0 < ((𝔭).1.1.word c.2.2).length := by rw [← hlenT]; exact hjl
  have hnone : letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) c.1
      ((𝔭).1.1.word c.2.1).length ((𝔭).1.1.word c.2.2).length 0 = none := by
    rw [letterSrcAt_eq_tableSrcAt]
    unfold headFresh at hhead
    simp only [Bool.and_eq_true] at hhead
    rw [← tableSrcAt_zero_isNone _ _ c.1 _ _ hnt] at hhead
    exact Option.isNone_iff_eq_none.mp hhead.1
  exact tableFreshG_terminal hB.segs G hB.coupons.listOneEq hB.once v hv r hr c hc hl 0 σ hj hnone hdir leaf fr

/-- **The own starts of an owner of the route carry the unit, in every group** (Lemma 14.24):
every carried position of an owner recipe of the respelled terminal state at a start variable of the recipe has the
unit as member at every value of the leaves and the frames in a group `G`. Its start variables read the leaving
outputs of its occurrences, the fresh outputs and the read inputs of its tables and the segments of its cuts
(`passCarriedR_start_one_group`), which start their strands at the unit; the members threaded to the atoms are those of
their segments (`threadInG_terminal`). This is the premise `hone` of `routeOwner_starts`, at `G = RT.Perms ⋊ H`. -/
theorem routeOwner_startOne {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (hshapes : RouteOwnerShapes (routeTable X (routeTyping X)) Xf (routeTableSide X).NT.listOne
      (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (routeRail X) (routeTable X (routeTyping X)).transportLabel p)
    (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm →
      Option (DecoSel (routeRd X) AccTerm))
    (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel (routeRd X) AccTerm) → Prop)
    (v : MacroVertex) (hv : v ∈ (𝔭).1.2.2) (recipe : Recipe) (hrc : v.1 = .inr recipe)
    (hW : WordsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 recipe)
    (hA : AtomsOK 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X) TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc 𝓢 𝓡𝓐 = []) :
    ∀ e ∈ 𝒫ℛ v recipe, recipeStartF 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 recipe 0 e.2.2 = true →
      ∀ leaf fr : ℕ → G, e.1.eval leaf fr = 1 := by
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hD := routeRecipeDatum_laws X hT hprobes typed hlabels hLC
  have hws : ∀ a, ((𝒫).word a).map Prod.fst = (𝒲).word a := fun a => word_eraseDecorated _ a
  have hR : OccInputsEmpty 𝓷𝓽 𝒲 𝓡𝓐 recipe := by
    intro c hc hl
    rw [routeDeco_word X hv hrc (recipeTriples_addresses recipe c hc).1]
    exact hshapes.occEmpty_respell hT.wellFormed.recipes _ hv recipe hrc c hc hl
  have hone : ∀ a ∈ recipe.addresses, ∀ σ ∈ 𝓢 (𝓡𝓐 a), (𝒫).len σ.1 = 1 := fun a ha σ hσ => by
    obtain ⟨t', ht'⟩ := hD.recipes.oneLetter v hv recipe hrc a ha σ hσ
    exact len_of_segWidth _ _ hws (segWidth_of_letter (routeDeco X p) (respellState p) ht')
  exact passCarriedR_start_one_group G 𝓷𝓽 𝒲 𝓡𝓐 𝓒 𝓢 𝒫 (routeEx X) 𝒦 (𝒸𝓌 v) (𝒸𝓋 v) (tabVOf 𝔭 v) (routeRail X)
    TableOK ((routeDeco X p).memOf 𝔭 v) hws recipe 0 0 [] hR hW hA (by simp [hsrc])
    (creatorsAt_decoOf 𝓷𝓽 (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt
      (routeDeco X p).segsAt (routeDeco X p).memOf 𝔭 v recipe hrc)
    (threadInG_terminal hB.segs G _ _ hB.coupons hB.once v hv recipe hrc) hone
    (occFreshG_terminal hB.segs G hB.coupons.listOneEq hB.once v hv recipe hrc)
    (routeTableFreshG X G hT hprobes typed hlabels hLC v hv recipe hrc)
    (routeInputUnitG X G hT hprobes typed hlabels hLC v hv recipe hrc)
    (cutsG_terminal hB.segs G (routeRail_dual X) v hv recipe hrc)

end Route

end SymPlGH.Record.Direct
