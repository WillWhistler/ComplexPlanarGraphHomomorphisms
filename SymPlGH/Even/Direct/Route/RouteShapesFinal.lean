module

public import SymPlGH.Even.Direct.RecipeAnchorsMoves
public import SymPlGH.Even.Direct.Route.RoutePrefixMoves
public import SymPlGH.Even.Direct.Route.RouteIslandDecoders
public import SymPlGH.Even.Direct.Route.RouteOldLabels
public import SymPlGH.Even.Direct.Route.RouteDecoderFlags
public import SymPlGH.Even.Direct.Route.RouteMoveTable
public import SymPlGH.Even.Direct.Seed.SeedOwnerReplay

/-!
# The shapes of the owners at the final states of the replay at the route

Lemmas 14.22, 14.23, 14.34 and 14.37.

The shapes of the owners at the route (`routeShapes`) are the shapes of the route (`RouteOwnerShapes`: a shape of the
route, anchored over every spelling, the occurrences on the empty word, the decoders on targets with legs, the caps
pure) at the table, the folded extraction, the flags of list `1` and of the decoders of the node tables, the table
sources, the rails and the transport label of the route. The core of every tag keeps them (`RouteCoreShapes`); the
core of tag `1` does, its steps being old steps (`routeCoreShapes_tag1`). The retirement keeps them: deleting a bare
detached COPY node keeps the owners (`routeShapes_deleteBare`), and retiring a root tree writes the owner of its island
(`routeShapes_retireState`), so the whole retirement keeps them (`routeShapes_retireAll`). The old letters are off the
rails (`routeRail_old`), so the cap of a completed owner of the seed, on a vacuum word of old letters by the typing of
its coupons (`routeTyped_old_out`), is pure and off the rails, and the closure of the island owner of a retired tree is
a closure of a chart of its shore (`ReplayTable.IslandCompletion.chartRawMem`), so its decoder caps lie inside its
island core. The transport label of the route is of list `1` (`routeListOne_transportLabel`), so no coupon of a
completed owner or of an island owner is a transport. With the shapes at the seed, the final states of the replay have
them (`routeShapes_final`), and at a respelled terminal state with the shapes the transports of the owners cross words
that are not empty (`routeTransportsLong_respell`, `routeTransportsLong_terminal`; Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open scoped NumberField BigOperators

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The shapes of the owners at the route** (Lemmas 14.23, 14.34, 14.36 and 14.37): the shapes of the route at the
table, the folded extraction, the flags of list `1` and of the decoders of the node tables, the table sources, the
rails and the transport label of the route. -/
abbrev routeShapes (p : MacroState) : Prop :=
  RouteOwnerShapes (routeTable X (routeTyping X)) (routeExtraction X) (routeTableSide X).NT.listOne
    (routeTableSide X).NT.decoder (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
    (routeTable X (routeTyping X)).transportLabel p

/-- **The core of tag `t` keeps the shapes of the owners at the route** (Section 14): from a state good at
a clock that writes the live map, at a row whose cut has tag `t`, the core of tag `t` of the design writes a state with
the shapes of the owners when the state has them. -/
def RouteCoreShapes (Λ c : ℕ) (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits) (t : Fin 5) :
    Prop :=
  ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = t →
    ∀ s : DirectState MacroState G kG, routeGood X Λ c (fun x => dartShore x) design x clock s →
    StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun x => dartShore x) x clock) s.1 →
    routeShapes X s.1 → routeShapes X ((design.core t).run (s, (trace D x).get ⟨clock, active⟩)).1

/-! ## The core of tag `1` -/

/-- **The core of tag `1` keeps the shapes of the owners at the route** (Lemmas 14.9 and 14.23): on
a written state it is
the black bigon move, whose steps are old steps (`tag1Write_oldSteps`): its owners are old owners, renamed, and grouping
junctions. -/
theorem routeCoreShapes_tag1 {Λ c : ℕ} (lt : ScaleLedgers G kG)
    {design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits}
    (hcore : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step) :
    RouteCoreShapes X Λ c design 1 := by
  intro x clock active cut tag s good den hs
  rw [hcore]
  set Tb := routeTable X (routeTyping X) with hTb
  set step := (trace D x).get ⟨clock, active⟩ with hstep
  set M := liveMapAt (fun x => dartShore x) x clock with hM₀
  set M' := liveMapAt (fun x => dartShore x) x (clock + 1) with hM'₀
  obtain ⟨hostIn, legs, physical, old, shape, -⟩ := den
  have col : M.Coloured := liveMapAt_coloured _ x clock active cut
  have sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i := liveMapAt_shored x clock
  have col' : M'.Coloured := liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
  have sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i :=
    liveMapAt_shored x (clock + 1)
  have hd : stepDart step = cut.dart.val := stepDart_of_cut cut
  have bb : M.BlackBigonAt (stepDart step) := by
    rw [hd]
    exact liveMapAt_blackBigonAt _ x clock active cut tag
  have cutStep : M.CutStep M' (dartCrosswalk M.count (M.bigonErased (stepDart step)))
      (fun o => M.bigonSplice (stepDart step) (M.rot o)) M.pair := by
    rw [hd]
    exact liveMapAt_succ_bigon _ x clock active cut (cut.bigon_kind (Or.inl tag))
  have noPass : ∀ v ∈ physical, v.1 ≠ .inl Tb.hostPass := fun v hv =>
    good.anchored.noHostPass v (shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hcn : CornerNodes Tb M s.1.1 hostIn := shape.cornerNodes Tb col sh noPass good.whiteLegs
  obtain ⟨root, stem, fringe, W, -⟩ := Shape.tag1State_next Tb _ M M' s.1 hostIn legs physical old shape col sh
    noPass (stepDart step) bb col' sh' cutStep
  have hM : M = LiveMap.ofSchedule step.1.1 (originalFaceBit x) ((fun x => dartShore x) x) :=
    liveMapAt_eq_step _ x clock active
  have hb : ∀ y ∈ s.1.1.2.1.map Prod.fst, y < s.1.freshBase := fun _ hy => s.1.drawingName_lt_freshBase hy
  rw [CoreProg.tag1Core_eq lt s hM W hcn bb]
  obtain ⟨ρ, -, hsteps⟩ := Tb.tag1Write_oldSteps M s.1.1 hostIn legs physical old root stem fringe W (stepDart step)
    bb s.1.freshBase hb Tb.matesOn_old (W.tag1_hrx bb) (W.tag1_hry bb)
  exact hs.of_oldSteps shape.wellFormed.recipes hsteps

/-! ## The retirement -/

/-- **Deleting a bare detached COPY node keeps the shapes of the owners** (Lemma 14.22): the program and the owners are
kept. -/
theorem routeShapes_deleteBare {s : MacroState} (wf : s.1.WellFormed) (hs : routeShapes X s) :
    routeShapes X ((routeTable X (routeTyping X)).deleteBareState s) :=
  hs.of_owners wf.recipes (more := []) (by simp [ReplayTable.deleteBareState, MacroState.withSubdrawing])
    fun v hv r hr => Or.inl ⟨v, List.erase_subset hv, hr⟩

/-- **The transport label of the route is of list `1`** (for Lemma 14.13). -/
theorem routeListOne_transportLabel :
    (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel = true :=
  decide_eq_true (by simp [routeCoreListOne, routeListOne] :
    (routeTable X (routeTyping X)).transportLabel ∈ routeCoreListOne (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).transportLabel (routeTable X (routeTyping X)).islandLabel)

/-- **Retiring a root tree keeps the shapes of the owners at the route** (Lemmas 14.22 and 14.37): the island tables
of the route, the island core labels of list `1`, the decoders and the vacua not of list `1`, the rails at the strands,
no vacuum and no island label a decoder, and the current of the vacuum an old letter. -/
theorem routeShapes_retireState {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b) {s : MacroState} (hs : routeShapes X s)
    (wf : s.1.WellFormed) (t : RootTree) (ω ℓ : ℕ) (good : t.Good (routeTable X (routeTyping X)) (macroWord s.1))
    (sub : (t.nodes (routeTable X (routeTyping X))).Subperm s.1.2.2) (hℓ : ℓ ∈ t.legs)
    (hω : ω ∈ (routeTable X (routeTyping X)).vacua t.shore) :
    routeShapes X ((routeTable X (routeTyping X)).retireState (routeTable X (routeTyping X)).islandLabel s t
      (Xf.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ) := by
  have core : ∀ k ∈ coreKinds (routeTable X (routeTyping X)), (routeTableSide X).NT.listOne
      (coreLabel (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel k) = true :=
    fun k hk => (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_core (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) _ _ hk
  have tabs := ((routeTable X (routeTyping X)).retireTables_letterSrcAt (routeCoreNodup X (routeTyping X))
    (listOne := (routeTableSide X).NT.listOne)
    fun b => core (.sl b) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))).2.1
  have hvold := (routeTable X (routeTyping X)).vacuaOld _ ω hω
  have htr : ∀ s, (routeTable X (routeTyping X)).transportLabel ∉ (routeTable X (routeTyping X)).decoders s :=
    fun s => ((routeTable X (routeTyping X)).transportApart.2.2.2.2 s).2
  exact hs.retireState wf t (Xf.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ good sub hℓ (routeListOne_old X ω hvold)
    (tabs t.shore _ _ ((I t.shore).chartRawMem ω hω))
    (fun _ => core (.sl t.shore) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
    (fun _ => core (.dl t.shore) (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl))))))
    (fun g hg => (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_listOne_decoder
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) _ htr (good.decoders g hg))
    ⟨routeRail_strand X (routeTyping X) t.shore, routeRail_strand X (routeTyping X) t.shore⟩ (routeRail_dualLetter X)
    (core (.cl t.shore ((I t.shore).chartRaw ω)) (mem_coreKinds (Or.inr ⟨_, (I t.shore).chartRawMem ω hω, rfl⟩)))
    (core (.cu t.shore) (mem_coreKinds (Or.inl (Or.inl rfl))))
    (core (.dp t.shore) (mem_coreKinds (Or.inl (Or.inr (Or.inl rfl)))))
    (routeDecoder_old X ω hvold) (routeDecoder_islandLabel X) ((I t.shore).chartRawMem ω hω)
    (routeListOne_transportLabel X) (Xf.letterOld t.shore ω hω)

/-- **The retirement keeps the shapes of the owners at the route** (Lemma 14.22): every deletion of
a bare detached COPY node
and every retirement of a root tree keeps them (`ReplayTable.retireRun_induction`). -/
theorem routeShapes_retireAll [DecidableEq (routeLetters X).K.K]
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction} (ιC : (routeLetters X).K.K →+* ℂ)
    (hιC : ∀ a, ιC (star a) = star (ιC a)) (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    {entrance : MacroState} {M : LiveMap} (col : M.Coloured) {s : MacroState}
    (h : StateWithDetached (routeTable X (routeTyping X)) entrance M s) (hs : routeShapes X s) :
    routeShapes X ((routeTable X (routeTyping X)).retireAll Xf I s) := by
  obtain ⟨hostIn, legs, detached, physical, old, shape⟩ := h
  exact (routeTable X (routeTyping X)).retireRun_induction ιC hιC I cand cubes apart col
    (fun s s' => routeShapes X s → routeShapes X s') (fun _ h => h) (fun _ _ _ h₁ h₂ h => h₂ (h₁ h))
    (fun _ _ _ _ shape' _ hs' => routeShapes_deleteBare X shape'.wellFormed hs')
    (fun _ _ _ _ t ω ℓ shape' _ hℓ good sub hω hs' =>
      routeShapes_retireState X I hs' shape'.wellFormed t ω ℓ good sub hℓ hω)
    s.1.2.2.length detached s physical old shape.detached_length_le shape hs

/-! ## The seed -/

/-- The source word of the type of an old label is empty. -/
theorem routeCouponType_fst (l : ℕ) : ((routeTableInputs X).couponType l).1 = [] := by
  unfold EvenTableInputs.couponType oldType
  split <;> rfl

/-- **The target word of the type of an old label reads old letters** (Theorem 14.1). -/
theorem routeCouponType_snd {l : ℕ} (hl : l ∈ (routeTable X (routeTyping X)).oldLabels) :
    ∀ y ∈ ((routeTableInputs X).couponType l).2, y.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  have hex : ∃ x', TableLabel.number x' = TableLabel.number x ∧ x'.IsOld = true := ⟨x, rfl, hx⟩
  unfold EvenTableInputs.couponType oldType
  rw [dite_eq_left hex]
  exact fun y hy => (routeTableInputs X).catalogue.letters _ hex.choose_spec.2 y hy

/-- **An old letter is off the rails** (Theorem 14.1): the old names lie below the two strands. -/
theorem routeRail_old (a : Letter) (h : a.1 ∈ (routeTable X (routeTyping X)).oldLetters) : routeRail X a = false := by
  have hlt : a.1 < (routeLetters X).letterCount := List.mem_range.mp h
  rw [routeRail_eq X (routeTyping X), decide_eq_false_iff_not, routeStrandL_eq X (routeTyping X),
    routeStrandR_eq X (routeTyping X)]
  omega

/-- **The target of a coupon of an old label of an owner reads old letters** at a state typed at the typing of the
route. -/
theorem routeTyped_old_out {m : MacroState} (hty : m.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    {v : MacroVertex} (hv : v ∈ m.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) {l s t : ℕ}
    (hl : l ∈ (routeTable X (routeTyping X)).oldLabels) (hc : (l, s, t) ∈ recipeTriples r) :
    ∀ b ∈ m.1.1.word t, b.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  have htc := hty.1 _ (mem_macroTypedCoupons_recipe hv hr hc) (EvenTableInputs.routeTypingAt_listOne_old hl)
  rw [routeTyping_types_old X hl, List.mem_singleton] at htc
  have e : m.1.1.word t = ((routeTableInputs X).couponType l).2 := congrArg Prod.snd htc
  intro b hb
  rw [e] at hb
  exact routeCouponType_snd X hl b hb

/-- **The owners of the owner seed have the shapes of the route** (Section 14): every owner of the seed is a
completed owner of the entrance, shifted to its copy of the words, on old labels; its occurrences read the empty word,
the type of an old label having the empty source, and none of its labels is a decoder; its one cap closes its vacuum
word, whose letters the typing of its coupons makes old, off the rails; the targets of its coupons are words of old
letters, so it reads old letters as a typed state. -/
theorem routeShapes_seed {n : ℕ} (Cp : FramedCyclicPresentation D n) {k : ℕ}
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
      (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k)
    (seedTyped : ∀ x, (design.seed.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (x : Input D) : routeShapes X (design.seed.run x).1 := by
  have hL := colourFields_length D.presentation.leftFields
  have hR := colourFields_length D.presentation.rightFields
  have hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (framedFieldsOf D false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c :=
    fun j c => colourFields_getD D.presentation.leftFields j c.val c.isLt
  have hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (framedFieldsOf D true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c :=
    fun j c => colourFields_getD D.presentation.rightFields j c.val c.isLt
  have roots := fieldRoots_of_cyclic (routeTable X (routeTyping X)) Cp (framedFieldsOf D) rfl hL hR hleft hright
  have hrun := seedOwnerProgramOf_run (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
    Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k Cp.tag_period_positive roots sitesLegal_framed
    (marksBounded_of_length (framedFieldsOf D) hL hR) x x.val.property.1.1
  have hty := seedTyped x
  rw [hseed, hrun] at hty ⊢
  have statesV : ∀ v ∈ (seedPlanOf x x.val.property.1.1 seedName (seedStateOf (routeTable X (routeTyping X))
      (routeEnt X) (framedFieldsOf D) (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 x)).verts,
      v.state < (routeEnt X).fieldCount v.shore := by
    intro v hv
    obtain ⟨u, rfl⟩ := mem_seedPlanOf_verts seedName x x.val.property.1.1 _ hv
    exact (seedStateOf_spec (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D) (framedLegal D)
      Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 roots sitesLegal_framed
      (marksBounded_of_length (framedFieldsOf D) hL hR) x u).1
  intro v hv r' hr'
  obtain ⟨kk, hk, r, hn, rfl, -⟩ := SeedPlan.ownerState_owner (routeTable X (routeTyping X)) (routeEnt X) _ seedName
    hv hr'
  have hfix := SeedPlan.nodes_fixedRecipe _ statesV _ (List.getElem_mem hk) r hn
  obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, rfl, hlab⟩ : ∃ lb la lc e₀ xB xA xc xIn xV w,
      r = completedOwner lb la lc e₀ xB xA xc xIn xV w ∧
        ∀ l ∈ r.labels, l ∈ (routeTable X (routeTyping X)).oldLabels := by
    rcases hfix with ⟨s, n', -, rfl⟩ | ⟨s, j, -, -, rfl⟩ | rfl
    · obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h⟩ := (routeEnt X).vnodeShape s n'
      exact ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h, (routeEnt X).vnodeLabels s n'⟩
    · obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h⟩ := (routeEnt X).jnShape s j
      exact ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h, (routeEnt X).jnLabels s j⟩
    · obtain ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h⟩ := (routeEnt X).edgeShape
      exact ⟨lb, la, lc, e₀, xB, xA, xc, xIn, xV, w, h, (routeEnt X).edgeLabels⟩
  have hb := hlab lb (by simp [completedOwner, completedMap, Expr.labels])
  have ha := hlab la (by simp [completedOwner, completedMap, Expr.labels])
  have hc := hlab lc (by simp [completedOwner, completedMap, Expr.labels])
  have he₀ : ((seedPlanOf x x.val.property.1.1 seedName (seedStateOf (routeTable X (routeTyping X)) (routeEnt X)
      (framedFieldsOf D) (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 x)).ownerState
        (routeTable X (routeTyping X)) (routeEnt X) seedName).1.1.word
      (e₀ + copyBase (seedProgram (routeTable X (routeTyping X)) (routeEnt X)).length
        (routeEnt X).fixedWords.length kk) = [] := by
    have htc := hty.1 _ (mem_macroTypedCoupons_recipe hv hr'
      (c := (lb, e₀ + copyBase (seedProgram (routeTable X (routeTyping X)) (routeEnt X)).length
        (routeEnt X).fixedWords.length kk,
        xB + copyBase (seedProgram (routeTable X (routeTyping X)) (routeEnt X)).length
          (routeEnt X).fixedWords.length kk))
      (by simp [completedOwner, completedMap, recipeTriples, Expr.shiftWords]))
      (EvenTableInputs.routeTypingAt_listOne_old hb)
    rw [routeTyping_types_old X hb, List.mem_singleton] at htc
    have e := congrArg Prod.fst htc
    rw [routeCouponType_fst] at e
    exact e
  set cb := copyBase (seedProgram (routeTable X (routeTyping X)) (routeEnt X)).length (routeEnt X).fixedWords.length kk
    with hcb
  refine ownerShapes_completedOwner (routeListOne_transportLabel X) (routeListOne_old X lb hb)
    (routeListOne_old X la ha) (routeListOne_old X lc hc) (routeDecoder_old X lb hb) (routeDecoder_old X la ha)
    (routeDecoder_old X lc hc) he₀ (fun a haw => routeRail_old X a ?_)
    (routeTyped_old_out X hty hv hr' (s := e₀ + cb) hb
      (by simp [completedOwner, completedMap, recipeTriples, Expr.shiftWords]))
    (routeTyped_old_out X hty hv hr' (s := e₀ + cb) ha
      (by simp [completedOwner, completedMap, recipeTriples, Expr.shiftWords]))
    (routeTyped_old_out X hty hv hr' (s := e₀ + cb) hc
      (by simp [completedOwner, completedMap, recipeTriples, Expr.shiftWords]))
  obtain ⟨-, hIn, hmid, -⟩ := completedOwner_typed (hty.2.2.1 v hv _ hr')
  have hmem := (congrArg (fun l => a ∈ l) hmid).mpr (List.mem_append_right _ (List.mem_append_right _ haw))
  rcases List.mem_append.mp hmem with h1 | h1
  · exact routeTyped_old_out X hty hv hr' (s := e₀ + cb) hc
      (by simp [completedOwner, completedMap, recipeTriples, Expr.shiftWords]) a h1
  · rw [hIn] at h1
    rcases List.mem_append.mp h1 with h2 | h2
    · exact routeTyped_old_out X hty hv hr' (s := e₀ + cb) hb
        (by simp [completedOwner, completedMap, recipeTriples, Expr.shiftWords]) a h2
    · exact routeTyped_old_out X hty hv hr' (s := e₀ + cb) ha
        (by simp [completedOwner, completedMap, recipeTriples, Expr.shiftWords]) a h2

/-! ## The final states -/

open scoped Classical in
/-- **The owners of the final states of the replay at the route have the shapes of the route** (Lemmas 14.23 and 14.37):
with the move identities of the replay at the route (`routePrefixMoves`), the shapes at the seed, and
the cores of the tags 0, 2, 3 and 4 keeping them, the invariant of the route with the shapes holds along the replay
(`PrefixMoves.result`); the core of tag 1 keeps them (`routeCoreShapes_tag1`) and so does the retirement
(`routeShapes_retireAll`). -/
theorem routeShapes_final [NumberField (Fld D d)] (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    (embedding : ScalarLedger G kG →* S.unit (Fld D d)) (faithful : Function.Injective embedding)
    (ι : Fld D d →+* (routeLetters X).K.K) [DecidableEq (routeLetters X).K.K]
    {Xf : (routeTable X (routeTyping X)).FoldedExtraction}
    (ιC : (routeLetters X).K.K →+* ℂ) (hιC : ∀ a, ιC (star a) = star (ιC a))
    (I : ∀ b, (routeTable X (routeTyping X)).IslandCompletion Xf b)
    (cand : ∀ b, (routeTable X (routeTyping X)).IslandCandidates Xf b (I b))
    (cubes : (routeTable X (routeTyping X)).OldWordCubes)
    (apart : ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false)
    (hvac : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, (routeTyping X).listOne ω = false →
      (([] : Word), [(Xf.vacLetter ω, true)]) ∈ (routeTyping X).types ω)
    (hcl : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ([(Xf.vacLetter ω, true)],
      [((routeTable X (routeTyping X)).L.strand b, true), ((routeTable X (routeTyping X)).L.strand b, false)]) ∈
        (routeTyping X).types ((routeTable X (routeTyping X)).islandLabel
          (.cl ((routeTable X (routeTyping X)).L.strand b) 0 ((I b).chartRaw ω))))
    {Λ c : ℕ} (hc : 100 ≤ c)
    (hΛ : ∀ b, (∀ l ∈ (routeTable X (routeTyping X)).islandLabels b, l ≤ Λ) ∧
      (∀ l ∈ (routeTable X (routeTyping X)).decoders b, l ≤ Λ) ∧
        ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ω ≤ Λ ∧ Xf.vacLetter ω ≤ Λ)
    (lt : ScaleLedgers G kG)
    (hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) = routeLedgerVal S embedding ι lt.q)
    {Cq : ℕ} (hqr : LedgerRep (routeLedgerVal S embedding ι) Cq
      ((routeTable X (routeTyping X)).q : (routeLetters X).K.K))
    (hc₁ : tag1GrowthConst (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) kG Cq ≤ c)
    (hΛ₁ : (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ)
    (design : DirectDesign D (G := G) (k := kG) d MacroState macroStateBits)
    (hcore₁ : ∀ s step, (design.core 1).run (s, step) = CoreProg.tag1Core (routeTable X (routeTyping X)) lt s step)
    (hretire : ∀ M : LiveMap, M.Coloured → ∀ (entrance : MacroState) (s : DirectState MacroState G kG) step,
      StateWithDetached (routeTable X (routeTyping X)) entrance M s.1 →
      s.1.nesting.length ≤ (portList s.1.1.2.2).length →
      design.retire.run (s, step) = ((routeTable X (routeTyping X)).retireAll Xf I s.1, s.2))
    (h₀ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 0)
    (h₂ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 2)
    (h₃ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 3)
    (h₄ : RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) 4)
    (seedTyped : ∀ x, (design.seed.run x).1.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (seedAnchor : ∀ x, RouteAnchor X (design.seed.run x).1)
    (seedNumbers : ∀ x, (design.seed.run x).1.NumbersBelow ((routeTable X (routeTyping X)).numberMax Λ c
      (inputMeasure (fun x => dartShore x) x) (2 * (trace D x).length) (design.seed.run x) 0))
    (seedNested : ∀ x, (design.seed.run x).1.nesting.length ≤ (portList (design.seed.run x).1.1.2.2).length)
    (seedWhiteLegs : ∀ x, ∀ i < (liveMapAt (fun x => dartShore x) x 0).count,
      (liveMapAt (fun x => dartShore x) x 0).black i = false →
        legName ((liveMapAt (fun x => dartShore x) x 0).name i) ∉ (design.seed.run x).1.1.ribbonNames)
    (seedDenotes : ∀ x, StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1
      (liveMapAt (fun x => dartShore x) x 0) (design.seed.run x).1)
    (seedValue : ∀ x, ι (fieldedValue D.presentation x.val.val.val.val) =
      ι (design.factor.run x) * (ι (ledgerValue S embedding (design.seed.run x).2) *
        stateDenote (routeTable X (routeTyping X)).alphabet (design.seed.run x).1))
    (hfits : ∀ x, (routeTable X (routeTyping X)).replaySizeBound Λ c (inputMeasure (fun x => dartShore x) x)
      (2 * (trace D x).length) (design.seed.run x) ≤ design.coefficient * ((InputBits D).size x + 1) ^ design.degree)
    (seedShapes : ∀ x, routeShapes X (design.seed.run x).1)
    (sh₀ : RouteCoreShapes X Λ c design 0) (sh₂ : RouteCoreShapes X Λ c design 2)
    (sh₃ : RouteCoreShapes X Λ c design 3) (sh₄ : RouteCoreShapes X Λ c design 4) :
    ∀ x, routeShapes X (design.replay.run x).1 := by
  have h₁ := routeCoreHalf_tag1 X lt (routeLedgerVal S embedding ι) (routeLedgerVal_injective S embedding ι faithful)
    hq hqr hc₁ hcore₁ hΛ₁
  have hcores : ∀ t, RouteCoreHalf X Λ c design (routeLedgerVal S embedding ι) t := by
    intro t
    match t with
    | 0 => exact h₀
    | 1 => exact h₁
    | 2 => exact h₂
    | 3 => exact h₃
    | 4 => exact h₄
  have hshapes : ∀ t, RouteCoreShapes X Λ c design t := by
    intro t
    match t with
    | 0 => exact sh₀
    | 1 => exact routeCoreShapes_tag1 X lt hcore₁
    | 2 => exact sh₂
    | 3 => exact sh₃
    | 4 => exact sh₄
  let moves : PrefixMoves S embedding ι (routeTable X (routeTyping X)) (fun x => dartShore x) design :=
    { good := fun x clock s => routeGood X Λ c (fun x => dartShore x) design x clock s ∧ routeShapes X s.1
      seedGood := fun x =>
        ⟨ReplayGood.seed (seedTyped x) (seedAnchor x) (seedNumbers x) (seedNested x) (seedWhiteLegs x), seedShapes x⟩
      seedDenotes := seedDenotes
      seedValue := seedValue
      step := fun x clock active cut s good den => by
        obtain ⟨g, d', v⟩ :=
          routeMove_good X ιC hιC I cand cubes apart hc hvac hcl hΛ hretire hcores x clock active cut s good.1 den
        refine ⟨⟨g, ?_⟩, d', v⟩
        obtain ⟨g₁, w₁, -⟩ := hcores cut.physicalTag x clock active cut rfl s good.1 den
        have col : (liveMapAt (fun x => dartShore x) x (clock + 1)).Coloured :=
          liveMapAt_coloured_le _ x (by omega : clock + 1 ≤ (trace D x).length)
        rw [DirectDesign.move_run, hretire _ col _ _ _ w₁ g₁.nested]
        exact routeShapes_retireAll X ιC hιC I cand cubes apart col w₁
          (hshapes cut.physicalTag x clock active cut rfl s good.1 den good.2)
      fits := fun x clock s hclock good => (ReplayGood.fits good.1 hclock).trans (hfits x) }
  exact fun x => (moves.result x).1.2

/-- **The transports of the owners of a respelled state of the route cross words that are not empty** (Section 14): at a
state with the shapes of the route whose owner recipes read words of its program, every transport coupon of an owner
of the respelled state reads a source word of at least two letters. -/
theorem routeTransportsLong_respell {p : MacroState} (hs : routeShapes X p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    TransportsLongAt (routeTable X (routeTyping X)).transportLabel (respellState p) :=
  RouteOwnerShapes.transportsLong_respell hs hwf

/-- **The transports of the owners of the respelled terminal state of the route cross words that are not empty**
(Section 14), at a terminal state with the shapes of the route. -/
theorem routeTransportsLong_terminal {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hs : routeShapes X p) : TransportsLongAt (routeTable X (routeTyping X)).transportLabel (respellState p) :=
  routeTransportsLong_respell X hs hT.wellFormed.recipes

end Route

end SymPlGH.Record.Direct
