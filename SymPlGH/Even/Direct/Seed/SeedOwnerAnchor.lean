module

public import SymPlGH.Even.Direct.Seed.SeedOwnersClauses
public import SymPlGH.Even.Direct.Seed.SeedOwnerReplay
public import SymPlGH.Even.Direct.Seed.SeedShapeWitness
public import SymPlGH.Even.Direct.Tag3.Tag3Anchor
public import SymPlGH.Even.Direct.Degree.DegreeTwoState
public import SymPlGH.Even.Direct.Route.RouteTag1
public import SymPlGH.Even.Direct.ShapeNumbers
public import SymPlGH.Even.Direct.Core.CoreSweepCap
public import SymPlGH.Even.Direct.Seed.SeedOwnerLabels
public import SymPlGH.Even.Direct.Seed.SeedLabelComponents
public import SymPlGH.Even.Direct.Seed.SeedStripLabels
public import SymPlGH.Even.Direct.CircleCutsSeed

/-!
# The anchor of the seed with every owner on its own block

See Lemma 14.23. The seed state with every
owner on its own block writes the live map at the clock `0` (`seed_owner_shape`). Its physical material is strips,
decoders and corners, so no node of it is a host passage (`seedPhysical_noPass`). Its old nodes are owners reading old
coupons without cup factors, so every node of the seed satisfies the node clauses (`seed_owner_anchorClauses`). Its
nesting record has one entry, and the live map has a black dart, whose corner has ports (`seed_owner_nested`). The
leg ribbons of the seed are those of the black darts, so no ribbon carries the leg name of a white dart
(`seed_owner_whiteLegs`). Its numbers are below every bound `B ≥ 5` above two to its word program, its names, the
labels of the record and the numbers of the word nodes of the seed program (`seed_owner_numbers`): its other word nodes
are an empty word and copies of the fixed words, and its events and strand starts lie on its ribbon words. When the
fixed recipes of the entrance are completed owners on distinct words whose coupons are of no list `1`, the seed
carries the label invariants (`seed_owner_routeLabels`) and has no circle cut (`seed_owner_nodeCutSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted
  SymPlGH.Record SymPlGH.Record.Direct.SeedMap SymPlGH.UnitEquation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (x : Input D) (well : (board D x).WellFormed)
  (state : PublicExteriorSite (seedGraph x) → ℕ)

/-- **No physical node of the seed is a host passage** (for Lemma 14.13): the strips of the stems,
and the decoder, the strips
and the corner of the fringe leaf of the first dart of a vertex. -/
theorem seedPhysical_noPass (shoreBit : Input D → ℕ → Bool) :
    ∀ v ∈ seedPhysical T E shoreBit x well state, v.1 ≠ .inl T.hostPass := by
  intro v hv
  obtain ⟨i, -, hv⟩ := List.mem_flatMap.mp hv
  unfold seedPhys at hv
  rcases List.mem_append.mp hv with hv | hv
  · rw [linkNodes_label _ _ _ v hv]
    exact fun e => T.strip_ne_hostPass _ (Sum.inl.inj e)
  · obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp hv
    unfold seedFringe at hf
    split_ifs at hf
    · rw [List.mem_singleton] at hf
      subst hf
      simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hvf
      rcases hvf with rfl | hvf | rfl
      · intro e
        have hd := E.decMem (seedDartVert x state i).shore (seedDartVert x state i).state
        rw [Sum.inl.inj e] at hd
        exact (T.hostPassApart.2.2.2.2.2 _).2.1 hd
      · rw [linkNodes_label _ _ _ v hvf]
        exact fun e => T.strip_ne_hostPass _ (Sum.inl.inj e)
      · exact fun e => T.corner_ne_hostPass _ (Sum.inl.inj e)
    · exact absurd hf List.not_mem_nil

variable (qne : (T.q : K') ≠ 0) (states : ∀ u, state u < E.fieldCount (shoreSide u))
  (grades : ∀ u, E.grade (shoreSide u) (state u) = gradeOf E.N (siteBlacks x u).length)

include qne states grades in
/-- **Every node of the seed satisfies the node clauses and none is a host passage** (for Lemma 14.13): the
seed writes the live map at the clock `0`, its corners, COPY nodes and physical material are coupon nodes off the
vacua and off the host passage, and its old nodes are owners reading old coupons without cup factors. -/
theorem seed_owner_anchorClauses :
    (∀ v ∈ ((seedPlanOf x well seedName state).ownerState T E seedName).1.2.2, v.1 ≠ .inl T.hostPass) ∧
      T.NodeClauses ((seedPlanOf x well seedName state).ownerState T E seedName).1.1
        ((seedPlanOf x well seedName state).ownerState T E seedName).1.2.2 := by
  have shape := seed_owner_shape T E (fun y => dartShore y) x well state qne states grades (fun _ _ => rfl)
    E.fixedOld E.zBased
  obtain ⟨root, stem, fringe, W⟩ := shape.writtenData
    (liveMapAt_coloured_le (fun y => dartShore y) x (Nat.zero_le (trace D x).length)) (liveMapAt_shored x 0)
    (seedPhysical_noPass T E x well state _)
  refine W.anchorClauses ⟨SeedPlan.ownerOld_nodeClauses _ _, fun v hv e => ?_, fun v hv r hr => ?_⟩
  · obtain ⟨k, hk, r, -, rfl⟩ := SeedPlan.mem_ownerOld hv
    cases e
  · exact shape.wellFormed.recipes v (List.mem_filter.mp hv).1 r hr

include qne states grades in
/-- **The nesting record of the seed lies within its ports** (Lemma 14.23): it has one entry, and the corner of a black
dart of the live map at the clock `0` has ports. -/
theorem seed_owner_nested :
    ((seedPlanOf x well seedName state).ownerState T E seedName).nesting.length ≤
      (portList ((seedPlanOf x well seedName state).ownerState T E seedName).1.2.2).length := by
  have shape := seed_owner_shape T E (fun y => dartShore y) x well state qne states grades (fun _ _ => rfl)
    E.fixedOld E.zBased
  set M := liveMapAt (fun y => dartShore y) x 0 with hM
  -- a black dart: the first dart or its mate
  have h0 : 0 < (board D x).dartCount := x.val.property.1.2.1
  obtain ⟨i, hi⟩ : ∃ i, i ∈ M.blackDarts := by
    by_cases hb : computedCheckerboardBit (board D x) ⟨0, h0⟩ = true
    · exact ⟨0, (zero_mem_blackDarts (fun y => dartShore y) x 0).mpr ⟨h0, hb⟩⟩
    · refine ⟨((board D x).pairing ⟨0, h0⟩).val, (zero_mem_blackDarts (fun y => dartShore y) x _).mpr
        ⟨((board D x).pairing ⟨0, h0⟩).isLt, ?_⟩⟩
      show computedCheckerboardBit (board D x) ((board D x).pairing ⟨0, h0⟩) = true
      rw [black_pairing x ⟨0, h0⟩]
      simpa using hb
  have hc : cornerNode (M.cornerLabel T.L i) (legName (M.name i))
      ((seedPlanOf x well seedName state).hin i) (hostName (M.name i)) ∈
        ((seedPlanOf x well seedName state).ownerState T E seedName).1.2.2 :=
    shape.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (by unfold LiveMap.corners; exact List.mem_map_of_mem hi)))))
  have hp : legName (M.name i) ∈ portList ((seedPlanOf x well seedName state).ownerState T E seedName).1.2.2 := by
    unfold portList
    exact List.mem_flatMap.mpr ⟨_, hc, by simp [cornerNode]⟩
  have hn : ((seedPlanOf x well seedName state).ownerState T E seedName).nesting = [(0, none)] := rfl
  rw [hn]
  exact List.length_pos_of_mem hp

/-- **The leg ribbons of a gadget are those of its darts**: every other ribbon has a kind other than `4`. -/
theorem gadgetRibbons_names (v : SeedVertex) :
    ∀ p ∈ gadgetRibbons T E seedName v, (∃ d ∈ v.darts, p.1 = seedName 4 d) ∨ ∃ t e, t ≠ 4 ∧ p.1 = seedName t e := by
  intro p hp
  simp only [gadgetRibbons, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | (rfl | rfl | rfl)) | ⟨d, hd, rfl⟩) | hp)
  · exact Or.inl ⟨d, hd, rfl⟩
  · exact Or.inr ⟨8, d, by omega, rfl⟩
  · exact Or.inr ⟨7, _, by omega, rfl⟩
  · exact Or.inr ⟨5, _, by omega, rfl⟩
  · exact Or.inr ⟨6, _, by omega, rfl⟩
  · exact Or.inr ⟨3, d, by omega, rfl⟩
  · rcases tailRibbons_names T E v.shore _ v.first v.rest p hp with ⟨c, -, h | h⟩ | ⟨c, -, h⟩
    · exact Or.inr ⟨0, c, by omega, h⟩
    · exact Or.inr ⟨1, c, by omega, h⟩
    · exact Or.inr ⟨2, c, by omega, h⟩

/-- **No ribbon of the seed carries the leg name of a white dart** (for Lemma 14.13): the names of the seed of kind `4`
are the legs of the black darts, and the names of other kinds are not multiples of `3`. -/
theorem seed_owner_whiteLegs (shoreBit : Input D → ℕ → Bool) :
    ∀ i < (liveMapAt shoreBit x 0).count, (liveMapAt shoreBit x 0).black i = false →
      legName ((liveMapAt shoreBit x 0).name i) ∉
        ((seedPlanOf x well seedName state).ownerState T E seedName).1.ribbonNames := by
  intro i hi hb hmem
  rw [liveMapAt_zero_count] at hi
  rw [liveMapAt_zero_name shoreBit x i hi, SeedPlan.ownerState_names] at hmem
  obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hmem
  obtain ⟨v, hv, hpv⟩ := List.mem_flatMap.mp hp
  rcases gadgetRibbons_names T E v p hpv with ⟨d, hd, hpd⟩ | ⟨t, e, ht, hpe⟩
  · rw [hpd] at hpi
    simp only [seedName, ↓reduceIte, legName] at hpi
    obtain rfl : d = i := by omega
    have hall : d ∈ (seedPlanOf x well seedName state).allDarts := List.mem_flatMap.mpr ⟨v, hv, hd⟩
    rw [seed_mem_allDarts shoreBit x well state d] at hall
    rw [(List.mem_filter.mp hall).2] at hb
    cases hb
  · rw [hpe] at hpi
    unfold seedName at hpi
    split_ifs at hpi with h4 h8
    · exact ht h4
    · simp only [legName, hostName] at hpi
      omega
    · simp only [legName] at hpi
      omega

/-- The seed program has at least two word nodes: the three one-letter words of the strands and the host are spelled
with three nodes each. -/
theorem two_le_seedProgram_length : 2 ≤ (seedProgram T E).length := by
  unfold seedProgram seedWordList
  rw [List.length_append, spellAll_length]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_singleton]
  omega

/-- The program of the seed with every owner on its own block extends the seed program by an empty word. -/
theorem seed_owner_programLength :
    (seedProgram T E).length + 1 ≤ ((seedPlanOf x well seedName state).ownerState T E seedName).1.1.length := by
  change (seedProgram T E).length + 1 ≤ (ownerProgram (seedProgram T E).length E.fixedWords.length
    ((seedPlanOf x well seedName state).state T E seedName)).length
  unfold ownerProgram
  rw [List.length_append, List.length_cons]
  exact Nat.add_le_add_left (Nat.le_add_left _ _) _

/-- **The bound on the numbers at the start of a run** is at least the names of the seed, two to its word program and
the labels `Λ`. -/
theorem ReplayTable.numberMax_zero_ge {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
    (Λ c n H : ℕ) (m : MacroState) (ℓ : ScalarLedger G k) :
    m.nameBound + 2 ^ m.1.1.length + Λ ≤ T.numberMax Λ c n H (m, ℓ) 0 := by
  unfold ReplayTable.numberMax
  have h1 : m.1.1.length ≤ stateMeasure (m, ℓ) + c * 0 * T.countBase c n H (m, ℓ) ^ 3 := by
    simp only [mul_zero, zero_mul, add_zero]
    unfold stateMeasure MacroState.objectCount
    dsimp only
    omega
  have h2 : 2 ^ m.1.1.length ≤ 2 ^ (stateMeasure (m, ℓ) + c * 0 * T.countBase c n H (m, ℓ) ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) h1
  rw [pow_zero, mul_one]
  dsimp only
  omega

include qne states grades in
/-- **The seed is a well-formed drawing**: it writes the live map at the clock `0`. -/
theorem seed_owner_wellFormed : ((seedPlanOf x well seedName state).ownerState T E seedName).1.WellFormed :=
  (seed_owner_shape T E (fun y => dartShore y) x well state qne states grades (fun _ _ => rfl) E.fixedOld
    E.zBased).wellFormed

include qne states grades in
/-- **The numbers of the seed are below `B`** (Lemma 14.23) when `B` is at least `5`, two to its
word program, its names,
the labels of the record and the numbers of the word nodes of the seed program: its coupon labels are labels of the
record, its other word nodes are an empty word and copies of the fixed words reading it, its events and strand starts
lie on its ribbon words, it has no probe and its nesting record is `[(0, none)]`. -/
theorem seed_owner_numbers {B : ℕ} (h5 : 5 ≤ B) (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hcodes : ∀ nd ∈ seedProgram T E, (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B)
    (hP : 2 ^ ((seedPlanOf x well seedName state).ownerState T E seedName).1.1.length ≤ B)
    (hnames : ((seedPlanOf x well seedName state).ownerState T E seedName).nameBound ≤ B) :
    ((seedPlanOf x well seedName state).ownerState T E seedName).NumbersBelow B := by
  set S := seedPlanOf x well seedName state with hS
  have shape := seed_owner_shape T E (fun y => dartShore y) x well state qne states grades (fun _ _ => rfl)
    E.fixedOld E.zBased
  obtain ⟨root, stem, fringe, W⟩ := shape.writtenData
    (liveMapAt_coloured_le (fun y => dartShore y) x (Nat.zero_le (trace D x).length)) (liveMapAt_shored x 0)
    (seedPhysical_noPass T E x well state _)
  have hlen : (S.ownerState T E seedName).1.1.length ≤ B := Nat.lt_two_pow_self.le.trans hP
  have darts := seedPlanOf_darts_nodup x well seedName state (seed_live x)
  have statesV : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore := by
    intro v hv
    obtain ⟨u, rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    exact states u
  -- the ribbon words of the seed are words of its program
  have hword : ∀ p ∈ S.ribbonWords T E seedName, p.2.length ≤ B := by
    intro p hp
    have he : p.1 ∈ (S.ownerState T E seedName).1.ribbonNames := by
      rw [SeedPlan.ownerState_names]
      exact List.mem_map_of_mem hp
    have e := S.ownerState_macroWord T E seedName_inj darts statesV he
    rw [lookupWord_of_mem _ (S.ribbons_nodup T E seedName seedName_inj darts) p hp] at e
    rw [← e]
    exact (macroWord_length_le _ _).trans hP
  have hZ : (seedProgram T E).length + 1 ≤ (S.ownerState T E seedName).1.1.length :=
    seed_owner_programLength T E x well state
  refine MacroState.NumbersBelow.of_shape shape h5
    (fun v hv l hl => hrec l (W.inl_mem_recordLabels shape.oldNodes v hv l hl)) hrec hlen hnames ?_ ?_ ?_ ?_ ?_
  · intro nd hnd
    have hk : (wordNodeCode nd).1 ≤ 4 := by
      cases nd with
      | letter a b => cases b <;> simp [wordNodeCode]
      | _ => simp [wordNodeCode]
    change nd ∈ ownerProgram (seedProgram T E).length E.fixedWords.length (S.state T E seedName) at hnd
    unfold ownerProgram at hnd
    rcases List.mem_append.mp hnd with hnd | hnd
    · exact ⟨by omega, (hcodes nd hnd).1, (hcodes nd hnd).2⟩
    · rcases List.mem_cons.mp hnd with rfl | hnd
      · simp only [wordNodeCode]
        omega
      · obtain ⟨u, -, hnd⟩ := List.mem_flatMap.mp hnd
        unfold copyBlock at hnd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hnd
        rw [List.mem_range] at ha
        have hF := fixedWords_le_seedProgram (T := T) (E := E)
        simp only [wordNodeCode]
        omega
  · intro ev hev iv hiv
    change ev ∈ (S.ribbonWords T E seedName).map (fun p =>
      (WiringEvent.continuation, [(S.stripSource seedName p.1, 0, p.2.length), (p.1, 0, p.2.length)])) at hev
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl
    · exact ⟨Nat.zero_le _, hword p hp⟩
    · exact ⟨Nat.zero_le _, hword p hp⟩
  · intro st hst
    change st ∈ seedStarts (S.ribbonWords T E seedName) at hst
    obtain ⟨p, hp, hst⟩ := List.mem_flatMap.mp hst
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst
    rw [List.mem_range] at hj
    exact hj.le.trans (hword p hp)
  · intro e he
    exact absurd he List.not_mem_nil
  · intro ne hne
    change ne ∈ [((0 : ℕ), (none : Option (ℕ × ℕ)))] at hne
    rw [List.mem_singleton] at hne
    subst hne
    exact ⟨Nat.zero_le _, fun p hp => by cases hp⟩

include qne states grades in
/-- **The seed carries the label invariants** (I1–I3 at the seed, Lemmas 14.23 and 14.34) when the fixed recipes of the
entrance are completed owners on distinct words, typed, with their coupons of no list `1`. -/
theorem seed_owner_routeLabels (layout : E.FixedLayout) (ty : EntranceTyped T E) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (hl : ∀ r, E.FixedRecipe r → ∀ c ∈ recipeTriples r, listOne c.1 = false) :
    T.RouteLabels listOne tsrc ((seedPlanOf x well seedName state).ownerState T E seedName) := by
  set S := seedPlanOf x well seedName state with hS
  have live := seed_live x
  have darts := seedPlanOf_darts_nodup x well seedName state live
  have cyc := seedPlanOf_cycles x well seedName state live
  have pairing := seedPlanOf_pairing x well seedName state live
  have statesV : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore := by
    intro v hv
    obtain ⟨u, rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    exact states u
  exact ⟨S.ownerState_ownerLabels T E seedName_inj darts statesV _ cyc pairing layout ty
      (seedPlanOf_good T E x well state qne states grades) listOne tsrc hl,
    S.ownerState_labelComponents T E listOne tsrc seedName_inj darts statesV _ cyc pairing,
    S.ownerState_stripLabels T E seedName_inj darts statesV⟩

include qne states grades in
/-- **The seed has no circle cut** (Section 14) when the fixed recipes of the entrance are completed owners on
distinct words, typed, with their coupons of no list `1`. -/
theorem seed_owner_nodeCutSum (layout : E.FixedLayout) (ty : EntranceTyped T E) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (hl : ∀ r, E.FixedRecipe r → ∀ c ∈ recipeTriples r, listOne c.1 = false) :
    nodeCutSum listOne tsrc rail ((seedPlanOf x well seedName state).ownerState T E seedName).1.1
      ((seedPlanOf x well seedName state).ownerState T E seedName).1.2.2 = 0 := by
  set S := seedPlanOf x well seedName state with hS
  have live := seed_live x
  have statesV : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore := by
    intro v hv
    obtain ⟨u, rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    exact states u
  exact SeedPlan.ownerState_nodeCutSum listOne tsrc rail T E S seedName_inj
    (seedPlanOf_darts_nodup x well seedName state live) statesV _ (seedPlanOf_cycles x well seedName state live)
    (seedPlanOf_pairing x well seedName state live) layout ty (seedPlanOf_good T E x well state qne states grades) hl

end SymPlGH.Record.Direct
