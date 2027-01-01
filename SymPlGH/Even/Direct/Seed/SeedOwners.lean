module

public import SymPlGH.Even.Direct.OwnerCopiesShape
public import SymPlGH.Even.Direct.Seed.SeedShape
public import SymPlGH.Even.Direct.Seed.SeedRouteTyped
public import SymPlGH.Even.Direct.Seed.SeedTyped
public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Even.Direct.Compile.CompileShapes
/-!
# The seed with every owner on its own block

See Lemma 14.23. The owners of the seed drawing are the fixed recipes of the entrance: every vertex state
of a normalized state, every junction of a grade and every edge coupon reads the same fixed words. In the seed state
(`SeedPlan.ownerState`) every owner reads its own copies of the fixed words (`ownerize`): the recipes of two owners
share no address, as the decorated replay of Lemma 14.34 needs (one segment list per recipe word, typed by the
ports of
one owner).

The seed state has the value of the drawing with the shared recipes (`SeedPlan.ownerState_denote`), it writes the live
map at the clock `0` with its moved owners as old nodes (`seed_owner_shape`, `seed_owner_denotes`), its owners are
typed (`SeedPlan.owner_ownersTyped`), its occurrences are typed (`SeedPlan.owner_routeTyped`), and the coupons of its
record expression are those of the fixed recipes (`SeedPlan.owner_macroLeaves`, `SeedPlan.owner_leavesBounded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The readings of a state on its blocks -/

/-- A list read node by node, each node at its position. -/
theorem flatMap_mapIdx_congr {α β γ : Type} : ∀ (l : List α) (f : ℕ → α → β) (g : β → List γ) (g' : α → List γ),
    (∀ k (hk : k < l.length), g (f k l[k]) = g' l[k]) → (l.mapIdx f).flatMap g = l.flatMap g'
  | [], _, _, _, _ => rfl
  | a :: l, f, g, g', h => by
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [List.mapIdx_cons, List.flatMap_cons, List.flatMap_cons, h0]
      congr 1
      exact flatMap_mapIdx_congr l (fun i => f (i + 1)) g g' fun k hk => h (k + 1) (by simp; omega)

section Readings

variable {Z F : ℕ} {m : MacroState}

/-- The moved recipe of a node at its position reads the words of the original. -/
theorem shift_words_of_within (hZ : m.1.1.length = Z) (hF : F ≤ Z)
    (within : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → r.Within F) {k : ℕ} (hk : k < m.1.2.2.length) {r : Expr}
    (hr : m.1.2.2[k].1 = .inr r) :
    ∀ a ∈ r.addresses, (ownerize Z F m).1.1.word (a + copyBase Z F k) = m.1.1.word a :=
  word_shift_copyBase hZ hF hk (within _ (List.getElem_mem hk) r hr)

/-- **The coupons of the drawing with their types are those of the state.** -/
theorem macroTypedCoupons_ownerize (hZ : m.1.1.length = Z) (hF : F ≤ Z) (hr : ∀ r ∈ m.1.2.1, r.2 ≤ Z)
    (within : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → r.Within F) :
    macroTypedCoupons (ownerize Z F m).1 = macroTypedCoupons m.1 := by
  have hW := macroWord_ownerize (F := F) hZ hr
  unfold macroTypedCoupons
  rw [ownerize_nodes, hW]
  refine flatMap_mapIdx_congr _ _ _ _ fun k hk => ?_
  rcases hv : m.1.2.2[k] with ⟨l | r, ps⟩
  · rfl
  · have h := shift_words_of_within hZ hF within hk (by rw [hv])
    simp only [ownerAt_inr, recipeTriples_shiftWords, List.map_map]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨a₁, a₂⟩ := recipeTriples_addresses r c hc
    simp only [Function.comp_apply, h _ a₁, h _ a₂]

/-- **The owners keep their typing.** -/
theorem ownersTyped_ownerize (hZ : m.1.1.length = Z) (hF : F ≤ Z) (hr : ∀ r ∈ m.1.2.1, r.2 ≤ Z)
    (within : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → r.Within F) (h : m.1.OwnersTyped) :
    (ownerize Z F m).1.OwnersTyped := by
  intro v hv recipe hrec
  obtain ⟨k, hk, rfl⟩ := mem_mapIdx_ownerAt hv
  rcases hu : m.1.2.2[k] with ⟨l | r, ps⟩
  · rw [hu] at hrec; cases hrec
  · rw [hu] at hrec
    simp only [ownerAt_inr, Sum.inr.injEq] at hrec
    subst hrec
    have typed := h _ (List.getElem_mem hk) r (by rw [hu])
    rw [hu] at typed
    show RecipeTyped (ownerize Z F m).1.1 (r.shiftWords (copyBase Z F k))
      (ps.flatMap (portWord (macroWord (ownerize Z F m).1)))
    rw [macroWord_ownerize hZ hr]
    exact recipeTyped_shiftWords (shift_words_of_within hZ hF within hk (by rw [hu])) typed

/-- **The list-`1` coupons of the owners stay shaped**, when no owner holds a transport (a moved copy of a word is one
piece). -/
theorem listOneShaped_ownerize {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {transportLabel : ℕ}
    {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop}
    {coreShape : ℕ → Word × Word → Prop} {cur : ℕ → Prop}
    (hZ : m.1.1.length = Z) (hF : F ≤ Z) (within : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → r.Within F)
    (notr : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 ≠ transportLabel)
    (h : m.ListOneShaped T transportLabel tr rail stripShape coreShape cur) :
    (ownerize Z F m).ListOneShaped T transportLabel tr rail stripShape coreShape cur := by
  intro v hv recipe hrec c hc
  obtain ⟨k, hk, rfl⟩ := mem_mapIdx_ownerAt hv
  rcases hu : m.1.2.2[k] with ⟨l | r, ps⟩
  · rw [hu] at hrec; cases hrec
  · rw [hu] at hrec
    simp only [ownerAt_inr, Sum.inr.injEq] at hrec
    subst hrec
    rw [recipeTriples_shiftWords, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    have hw := shift_words_of_within hZ hF within hk (by rw [hu])
    obtain ⟨a₁, a₂⟩ := recipeTriples_addresses r c₀ hc₀
    have ntr := notr _ (List.getElem_mem hk) r (by rw [hu]) c₀ hc₀
    obtain ⟨o1, o2, o3, o4, -, o6⟩ := h _ (List.getElem_mem hk) r (by rw [hu]) c₀ hc₀
    simp only [hw _ a₁, hw _ a₂]
    exact ⟨o1, o2, o3, o4, fun e => absurd e ntr, o6⟩

/-- **The occurrences of the state stay typed**, when no owner holds a transport. -/
theorem routeTyped_ownerize {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {R : RouteTyping}
    (hZ : m.1.1.length = Z) (hF : F ≤ Z) (hr : ∀ r ∈ m.1.2.1, r.2 ≤ Z)
    (within : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → r.Within F)
    (notr : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 ≠ T.transportLabel)
    (h : m.RouteTyped T R) : (ownerize Z F m).RouteTyped T R := by
  obtain ⟨occ, labels, owners, shaped⟩ := h
  have e := macroTypedCoupons_ownerize hZ hF hr within
  refine ⟨fun c hc hl => occ c (e ▸ hc) hl, fun c hc hl => labels c (e ▸ hc) hl,
    ownersTyped_ownerize hZ hF hr within owners, listOneShaped_ownerize hZ hF within notr shaped⟩

end Readings

/-! ## The seed on its blocks -/

section Seed

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- **The seed state with every owner on its own block** (for Lemma 14.13): the seed drawing whose vertex
states, junctions and edge coupons read their own copies of the fixed words of the entrance. -/
def SeedPlan.ownerState (S : SeedPlan) : MacroState :=
  ownerize (seedProgram T E).length E.fixedWords.length (S.state T E nm)

/-- The old nodes of the seed state: its owners on their blocks. -/
def SeedPlan.ownerOld (S : SeedPlan) : List MacroVertex :=
  (S.ownerState T E nm).1.2.2.filter fun v => v.1.isRight

variable {T E nm}

/-- The fixed words lie at the start of the seed program. -/
theorem fixedWords_le_seedProgram : E.fixedWords.length ≤ (seedProgram T E).length := by
  simp [seedProgram]

/-- A word spelled after a program lies at most at the end of the spelled words. -/
theorem spellAddr_le : ∀ (p : ℕ) (ws : List Word) (k : ℕ), spellAddr p ws k ≤ p + (spellAll p ws).length
  | p, [], _ => by simp [spellAddr]
  | p, w :: ws, 0 => by simp only [spellAddr, spellAll, List.length_append, spell_length]; omega
  | p, w :: ws, k + 1 => by
      have := spellAddr_le (p + 2 * w.length + 1) ws k
      simp only [spellAddr, spellAll, List.length_append, spell_length] at this ⊢
      omega

/-- The address of a seed word is at most the length of the seed program. -/
theorem seedAddr_le (w : Word) : seedAddr T E w ≤ (seedProgram T E).length := by
  have := spellAddr_le E.fixedWords.length (seedWordList T E) ((seedWordList T E).idxOf w)
  simpa [seedAddr, seedProgram] using this

/-- The ribbons of the seed read their words at most at the end of the seed program. -/
theorem SeedPlan.ribbons_le (S : SeedPlan) : ∀ r ∈ (S.state T E nm).1.2.1, r.2 ≤ (seedProgram T E).length := by
  intro r hr
  simp only [SeedPlan.state, SeedPlan.macro, List.mem_map] at hr
  obtain ⟨p, -, rfl⟩ := hr
  exact seedAddr_le p.2

/-- The recipes of a tail are the completed junctions of the entrance. -/
theorem tailNodes_recipe (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ), ∀ v ∈ tailNodes T E s nm g d ds, ∀ r,
    v.1 = .inr r → ∃ j, r = E.jn s j
  | _, _, [] => by simp [tailNodes]
  | g, d, e :: rest => by
      intro v hv r hr
      simp only [tailNodes, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · simp only [junctionNode, Sum.inr.injEq] at hr
        exact ⟨g, hr.symm⟩
      · simp [stripNode] at hr
      · exact tailNodes_recipe s _ e rest v hv r hr

/-- **The recipes of the seed are the fixed recipes of the entrance**: a completed vertex state, a completed junction
or the edge coupon. -/
theorem SeedPlan.nodes_recipe (S : SeedPlan) : ∀ v ∈ S.nodes T E nm, ∀ r, v.1 = .inr r →
    (∃ s n, r = E.vnode s n) ∨ (∃ s j, r = E.jn s j) ∨ r = E.edge := by
  intro v hv r hr
  simp only [SeedPlan.nodes, SeedPlan.gadgets, SeedPlan.others, SeedPlan.edgeNodes, List.mem_append,
    List.mem_flatMap, List.mem_map] at hv
  rcases hv with ⟨u, -, hv⟩ | ⟨u, -, c, -, rfl⟩ | ⟨e, -, rfl⟩
  · simp only [gadgetNodes, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | hv
    · simp [cornerNode] at hr
    · simp [cornerNode] at hr
    · simp [decoderNode] at hr
    · simp only [vstateNode, Sum.inr.injEq] at hr
      exact Or.inl ⟨_, _, hr.symm⟩
    · simp [copyNode] at hr
    · obtain ⟨j, hj⟩ := tailNodes_recipe u.shore _ _ _ v hv r hr
      exact Or.inr (Or.inl ⟨_, j, hj⟩)
  · simp [SeedPlan.otherCorner, cornerNode] at hr
  · simp only [SeedPlan.edgeNode, Sum.inr.injEq] at hr
    exact Or.inr (Or.inr hr.symm)

/-- The recipes of the seed read the fixed words. -/
theorem SeedPlan.nodes_within (S : SeedPlan) :
    ∀ v ∈ S.nodes T E nm, ∀ r, v.1 = .inr r → r.Within E.fixedWords.length := by
  intro v hv r hr
  rcases S.nodes_recipe v hv r hr with ⟨s, n, rfl⟩ | ⟨s, j, rfl⟩ | rfl
  · exact E.vnodeWithin s n
  · exact E.jnWithin s j
  · exact E.edgeWithin

/-- **The recipes of the seed hold no transport**: their coupons are old. -/
theorem SeedPlan.nodes_notTransport (S : SeedPlan) :
    ∀ v ∈ S.nodes T E nm, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 ≠ T.transportLabel := by
  intro v hv r hr c hc e
  have hl : c.1 ∈ r.labels := by
    rw [← recipeTriples_fst]
    exact List.mem_map_of_mem hc
  have hold : c.1 ∈ T.oldLabels := by
    rcases S.nodes_recipe v hv r hr with ⟨s, n, rfl⟩ | ⟨s, j, rfl⟩ | rfl
    · exact E.vnodeLabels s n _ hl
    · exact E.jnLabels s j _ hl
    · exact E.edgeLabels _ hl
  exact T.transportApart.1 (e ▸ hold)

/-- **The value of the seed state** is that of the seed drawing with the shared recipes (for Lemma 14.13). -/
theorem SeedPlan.ownerState_denote (S : SeedPlan) :
    stateDenote T.alphabet (S.ownerState T E nm) = stateDenote T.alphabet (S.state T E nm) :=
  stateDenote_ownerize T.alphabet rfl fixedWords_le_seedProgram S.ribbons_le S.nodes_within

/-- **The owners of the seed state are typed** (for Lemma 14.13). -/
theorem SeedPlan.owner_ownersTyped (S : SeedPlan) (ty : EntranceTyped T E)
    (good : S.Good T E nm (macroWord (S.macro T E nm))) (pairing : S.Pairing) :
    (S.ownerState T E nm).1.OwnersTyped :=
  ownersTyped_ownerize rfl fixedWords_le_seedProgram S.ribbons_le S.nodes_within (S.ownersTyped ty good pairing)

/-- **The occurrences of the seed state are typed** (for Lemma 14.13). -/
theorem SeedPlan.owner_routeTyped {R : RouteTyping} (S : SeedPlan) (st : SeedTyped T R E)
    (good : S.Good T E nm (macroWord (S.macro T E nm))) (pairing : S.Pairing) :
    (S.ownerState T E nm).RouteTyped T R :=
  routeTyped_ownerize rfl fixedWords_le_seedProgram S.ribbons_le S.nodes_within S.nodes_notTransport
    (S.seed_routeTyped st good pairing)

end Seed

/-! ## The seed state writes the live map -/

section Shape

open SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

/-- Link nodes are coupon nodes. -/
theorem linkNodes_isLeft (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes label prev links,
    v.1.isLeft = true
  | _, [], v, hv => absurd hv List.not_mem_nil
  | prev, (y₁, y₂, next, fromRoot) :: rest, v, hv => by
      simp only [linkNodes, List.mem_cons] at hv
      rcases hv with rfl | hv
      · cases fromRoot <;> rfl
      · exact linkNodes_isLeft label next rest v hv

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (shoreBit : Input D → ℕ → Bool) (x : Input D)
  (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)

/-- The nodes of the seed other than the old nodes are coupon nodes: corners, COPY nodes, strips and decoders. -/
theorem seed_coupons : ∀ v ∈ (liveMapAt shoreBit x 0).corners T.L (seedPlanOf x well seedName state).hin ++
    (liveMapAt shoreBit x 0).copies T.L (seedLegs x state) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      seedPhysical T E shoreBit x well state, v.1.isLeft = true := by
  intro v hv
  simp only [List.mem_append, List.map_nil, List.not_mem_nil, or_false] at hv
  rcases hv with (hv | hv) | hv
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    rfl
  · obtain ⟨i, -, hv⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hv with hv | hv
    · exact linkNodes_isLeft _ _ _ v hv
    · obtain ⟨f, -, hv⟩ := List.mem_flatMap.mp hv
      simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | hv | rfl
      · rfl
      · exact linkNodes_isLeft _ _ _ v hv
      · rfl

/-- **The seed state writes the live map at the clock `0`** (for Lemma 14.13), with its owners on
their blocks as its old nodes. -/
theorem seed_owner_shape (qne : (T.q : K') ≠ 0) (states : ∀ u, state u < E.fieldCount (shoreSide u))
    (grades : ∀ u, E.grade (shoreSide u) (state u) = gradeOf E.N (siteBlacks x u).length)
    (hshore : ∀ d, d < (board D x).dartCount → shoreBit x d = dartShore x d)
    (fixedOld : ∀ w < E.fixedWords.length, ∀ a ∈ E.fixedWords.word w, a.1 ∈ T.oldLetters)
    (zBased : ∀ s n, n < E.fieldCount s → PathChain T.letterPath 1 (E.zword s n)) :
    Shape T ((seedPlanOf x well seedName state).ownerState T E seedName) (liveMapAt shoreBit x 0)
      ((seedPlanOf x well seedName state).ownerState T E seedName) (seedPlanOf x well seedName state).hin
      (seedLegs x state) [] (seedPhysical T E shoreBit x well state)
      ((seedPlanOf x well seedName state).ownerOld T E seedName) := by
  set S := seedPlanOf x well seedName state
  have shape := seed_shape T E shoreBit x well state qne states grades hshore fixedOld zBased
  have owners : ∀ v ∈ S.oldNodes T E seedName, v.1.isRight = true := by
    intro v hv
    obtain ⟨r, hr, -⟩ := oldNodes_recipe T E S v hv
    rw [hr]; rfl
  have within : ∀ v ∈ S.oldNodes T E seedName, ∀ r, v.1 = .inr r → r.Within E.fixedWords.length := by
    intro v hv r hr
    obtain ⟨r', hr', hw, -⟩ := oldNodes_recipe T E S v hv
    rw [hr'] at hr
    cases hr
    exact hw
  exact shape.ownerize_state rfl fixedWords_le_seedProgram (macroWord_ownerize rfl S.ribbons_le)
    (seed_coupons T E shoreBit x well state) owners within

/-- **The seed state denotes the live map at the clock `0`.** -/
theorem seed_owner_denotes (qne : (T.q : K') ≠ 0) (states : ∀ u, state u < E.fieldCount (shoreSide u))
    (grades : ∀ u, E.grade (shoreSide u) (state u) = gradeOf E.N (siteBlacks x u).length)
    (hshore : ∀ d, d < (board D x).dartCount → shoreBit x d = dartShore x d)
    (fixedOld : ∀ w < E.fixedWords.length, ∀ a ∈ E.fixedWords.word w, a.1 ∈ T.oldLetters)
    (zBased : ∀ s n, n < E.fieldCount s → PathChain T.letterPath 1 (E.zword s n)) :
    StateDenotes T ((seedPlanOf x well seedName state).ownerState T E seedName) (liveMapAt shoreBit x 0)
      ((seedPlanOf x well seedName state).ownerState T E seedName) := by
  refine ⟨_, _, _, _, seed_owner_shape T E shoreBit x well state qne states grades hshore fixedOld zBased,
    fun h => ?_⟩
  rw [liveMapAt_zero_count] at h
  exact absurd h (Nat.pos_iff_ne_zero.mp x.val.property.1.2.1)

end Shape

end SymPlGH.Record.Direct
