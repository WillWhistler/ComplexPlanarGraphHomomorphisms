module

public import SymPlGH.Even.Direct.Seed.SeedShapeFaces
public import SymPlGH.Even.Direct.Seed.SeedReplays
public import SymPlGH.Even.Direct.Seed.SeedPlaneDrawing
public import SymPlGH.Even.Direct.Seed.SeedCopyRot
public import SymPlGH.Even.Direct.Seed.SeedOldBased

/-!
# The seed state writes the live map at the clock `0`

Lemmas 14.3 and 14.23: the seed state of an input is a `Shape` of
the live map at the clock `0`, with the entrance the seed state itself (`seed_shape`), hence it
denotes it (`seed_denotes`). The hypotheses are the shore reading of the darts, the letters of the
fixed words of the entrance recipes (old), and the decoder input words (based at the source one).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

section Normal

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')

/-- **The owner normal form survives appending words** to the word program. -/
theorem ownerNormalForm_append (ws more : WordProgram) (r : Expr) (hr : r.Within ws.length)
    (h : T.OwnerNormalForm ws r) : T.OwnerNormalForm (ws ++ more) r := by
  obtain ⟨vb,va,J,rfl,hb,ha,nat⟩ := h
  obtain ⟨⟨wb,wa⟩,wJ⟩ := hr
  have vac : ∀ s e, e.Within ws.length → T.VacuumFactor ws s e → T.VacuumFactor (ws ++ more) s e := by
    intro s e we hv
    rcases hv with ⟨w,rfl,hw⟩ | hv
    · exact Or.inl ⟨w,rfl,by rw [WordProgram.word_append ws more we]; exact hw⟩
    · exact Or.inr hv
  refine ⟨vb,va,J,rfl,vac _ _ wb hb,vac _ _ wa ha,fun n h hp => ?_⟩
  rw [(Expr.words_append ws more J wJ).1,(Expr.words_append ws more J wJ).2,Expr.eval_append T.alphabet ws more J wJ]
  exact nat n h hp

/-- **The owner form survives appending words** to the word program. -/
theorem ownerForm_append (ws more : WordProgram) (r : Expr) (hr : r.Within ws.length)
    (h : T.OwnerForm ws r) : T.OwnerForm (ws ++ more) r := by
  obtain ⟨vb,va,J,rfl,hb,ha,nat⟩ := h
  obtain ⟨⟨wb,wa⟩,wJ⟩ := hr
  have open_ : ∀ s e, e.Within ws.length → T.OpenFactor ws s e → T.OpenFactor (ws ++ more) s e := by
    intro s e we hv
    rcases hv with (⟨w,rfl,hw⟩ | hv) | hv
    · exact Or.inl (Or.inl ⟨w,rfl,by rw [WordProgram.word_append ws more we]; exact hw⟩)
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv
  refine ⟨vb,va,J,rfl,open_ _ _ wb hb,open_ _ _ wa ha,fun n h hp => ?_⟩
  rw [(Expr.words_append ws more J wJ).1,(Expr.words_append ws more J wJ).2,Expr.eval_append T.alphabet ws more J wJ]
  exact nat n h hp

end Normal

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)

/-- The old nodes of the seed are owners of the fixed recipes of the entrance. -/
theorem oldNodes_recipe (S : SeedPlan) : ∀ u ∈ S.oldNodes T E seedName, ∃ r, u.1 = .inr r ∧
    r.Within E.fixedWords.length ∧ (∀ l ∈ r.labels, l ∈ T.oldLabels) ∧ T.OwnerNormalForm E.fixedWords r := by
  intro u hu
  unfold SeedPlan.oldNodes at hu
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨v,_,hu⟩ := List.mem_flatMap.mp hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_,rfl,E.vnodeWithin _ _,E.vnodeLabels _ _,E.vnodeNormal _ _⟩
    · have : ∀ g d (ds : List ℕ), ∀ u ∈ tailJns T E seedName v.shore g d ds, ∃ r, u.1 = .inr r ∧
          r.Within E.fixedWords.length ∧ (∀ l ∈ r.labels, l ∈ T.oldLabels) ∧ T.OwnerNormalForm E.fixedWords r := by
        intro g d ds
        induction ds generalizing g d with
        | nil => simp [tailJns]
        | cons e rest ih =>
            intro u hu
            simp only [tailJns,List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ⟨_,rfl,E.jnWithin _ _,E.jnLabels _ _,E.jnNormal _ _⟩
            · exact ih _ _ u hu
      exact this _ _ _ u hu
  · simp only [SeedPlan.edgeNodes,List.mem_map] at hu
    obtain ⟨_,_,rfl⟩ := hu
    exact ⟨_,rfl,E.edgeWithin,E.edgeLabels,E.edgeNormal⟩

/-- The seed wiring is well formed. -/
theorem seed_wiringWellFormed (S : SeedPlan) : WiringWellFormed (S.state T E seedName).wiring := by
  have h1 : WiringEvent.continuation ≠ WiringEvent.cut := by decide
  have h2 : WiringEvent.continuation ≠ WiringEvent.join := by decide
  have h3 : WiringEvent.continuation ≠ WiringEvent.subdivide := by decide
  refine ⟨fun ev hev => ?_,fun i j hi _ hc => ?_,fun i j hi hj out hout iv hiv hio => ?_⟩
  · simp only [SeedPlan.state,MacroState.wiring,List.mem_map] at hev
    obtain ⟨p,_,rfl⟩ := hev
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,_,_,rfl,rfl⟩)))
  · exfalso
    simp only [SeedPlan.state,MacroState.wiring,List.getElem_map,WiringEvent.CreatesRibbons] at hc
    rcases hc with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  · -- an output read by an earlier event is a ribbon continued onto itself: the output of a strip is no source
    obtain ⟨p, -, hp⟩ := List.mem_map.mp (List.getElem_mem hi :
      (S.state T E seedName).wiring[i] ∈ (S.ribbonWords T E seedName).map fun p =>
        (WiringEvent.continuation,[(S.stripSource seedName p.1,0,p.2.length),(p.1,0,p.2.length)]))
    obtain ⟨q, -, hq⟩ := List.mem_map.mp (List.getElem_mem (by omega : j < (S.state T E seedName).wiring.length) :
      (S.state T E seedName).wiring[j] ∈ (S.ribbonWords T E seedName).map fun p =>
        (WiringEvent.continuation,[(S.stripSource seedName p.1,0,p.2.length),(p.1,0,p.2.length)]))
    rw [← hp] at hout ⊢
    rw [← hq] at hiv
    simp only [WiringEvent.outputs,WiringEvent.inputs,WiringEvent.inputCount,h2,↓reduceIte,List.drop_succ_cons,
      List.drop_zero,List.take_succ_cons,List.take_zero,List.mem_singleton] at hout hiv
    subst hout
    subst hiv
    dsimp only at hio
    by_cases hs : S.stripSource seedName p.1 = p.1
    · rw [hs]
      exact ⟨_,rfl⟩
    · exact absurd hio (S.stripSource_ne_output seedName seedName_inj hs)

/-- A seed start is a position of a ribbon word. -/
theorem mem_seedStarts {rw : List (ℕ × Word)} {s : StrandStart} :
    s ∈ seedStarts rw ↔ ∃ p ∈ rw, ∃ j < p.2.length, s = (p.1,j) := by
  simp only [seedStarts,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨p,hp,j,hj,rfl⟩; exact ⟨p,hp,j,hj,rfl⟩
  · rintro ⟨p,hp,j,hj,rfl⟩; exact ⟨p,hp,j,hj,rfl⟩

/-- The junctions of a tail touch ribbons of old letters only. -/
theorem tailJns_oldPorts (S : SeedPlan) (word : ℕ → Word) (s : Bool) :
    ∀ (g d : ℕ) (ds : List ℕ), TailWords T E s seedName word g d ds →
      ∀ v ∈ tailJns T E seedName s g d ds, ∀ p ∈ v.2, ∀ a ∈ word p.1, a.1 ∈ T.oldLetters
  | _, _, [], _ => by simp [tailJns]
  | g, d, e :: rest, h => by
      intro v hv p hp a ha
      simp only [tailJns,List.mem_cons] at hv
      rcases hv with rfl | hv
      · obtain ⟨h0,h1,h2,_,_,_⟩ := h
        simp only [junctionNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl
        · rw [h0] at ha; exact E.strOld _ _ a ha
        · rw [h1] at ha; exact E.strOld _ _ a ha
        · rw [h2] at ha; exact E.strOld _ _ a ha
      · exact tailJns_oldPorts S word s _ e rest h.2.2.2.2.2 v hv p hp a ha

/-- **The old nodes of the seed touch ribbons of old letters only** (Lemma 14.20): vertex states, junctions and
edge coupons on strings and decoder inputs. -/
theorem SeedPlan.seed_oldPorts (S : SeedPlan) (good : S.Good T E seedName (macroWord (S.macro T E seedName)))
    (pairing : S.Pairing) :
    ∀ v ∈ S.oldNodes T E seedName, ∀ p ∈ v.2, ∀ a ∈ macroWord (S.macro T E seedName) p.1, a.1 ∈ T.oldLetters := by
  intro v hv p hp a ha
  unfold SeedPlan.oldNodes at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [vstateNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · rw [tailWords_head T E seedName u.shore _ (good.wTail u hu)] at ha; exact E.strOld _ _ a ha
      · rw [good.wDecIn u hu] at ha; exact E.zOld _ _ a ha
    · exact tailJns_oldPorts T E S _ u.shore _ _ _ (good.wTail u hu) v hv p hp a ha
  · simp only [SeedPlan.edgeNodes,List.mem_map] at hv
    obtain ⟨e,he,rfl⟩ := hv
    have mem := fun d (h : d ∈ [e.1,e.2]) => pairing.perm.subset (List.mem_flatMap.mpr ⟨e,he,h⟩)
    simp only [SeedPlan.edgeNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · rw [S.dropWord_dart good (mem e.1 (by simp))] at ha; exact E.strOld _ _ a ha
    · rw [S.dropWord_dart good (mem e.2 (by simp))] at ha; exact E.strOld _ _ a ha

/-- The ribbons of the seed are named by its record (the entrance continuations). -/
theorem SeedPlan.seed_entranceNames (S : SeedPlan) :
    ∀ e ∈ (S.state T E seedName).1.2.1.map Prod.fst, e ∈ recordNames (S.state T E seedName).wiring := by
  intro e he
  have hn := S.ribbonNames_eq T E seedName
  simp only [Macro.ribbonNames] at hn
  have he' : e ∈ (S.ribbonWords T E seedName).map Prod.fst := by rw [← hn]; exact he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he'
  refine List.mem_flatMap.mpr
    ⟨(WiringEvent.continuation,[(S.stripSource seedName q.1,0,q.2.length),(q.1,0,q.2.length)]),?_,by simp⟩
  simp only [SeedPlan.state,MacroState.wiring,List.mem_map]
  exact ⟨q,hq,rfl⟩

/-- The word of a name in a list of named words (the empty word for an absent name). -/
def lookupWord (rw : List (ℕ × Word)) (e : ℕ) : Word := ((rw.find? fun p => p.1 = e).map Prod.snd).getD []

/-- Looking up a word in a list headed by `p` checks `p` first. -/
theorem lookupWord_cons (p : ℕ × Word) (rw : List (ℕ × Word)) (e : ℕ) :
    lookupWord (p :: rw) e = if p.1 = e then p.2 else lookupWord rw e := by
  unfold lookupWord
  by_cases h : p.1 = e <;> simp [h]

/-- Looking up the key of an entry of a table with distinct keys gives its word. -/
theorem lookupWord_of_mem : ∀ (rw : List (ℕ × Word)), (rw.map Prod.fst).Nodup → ∀ q ∈ rw, lookupWord rw q.1 = q.2
  | [], _, q, hq => absurd hq List.not_mem_nil
  | p :: rw, nd, q, hq => by
      rw [lookupWord_cons]
      rcases List.mem_cons.mp hq with rfl | hq'
      · simp
      · have hne : p.1 ≠ q.1 := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_map_of_mem hq')
        simp only [hne, ↓reduceIte]
        exact lookupWord_of_mem rw (List.nodup_cons.mp nd).2 q hq'

/-- Looking up a key that is not listed gives the empty word. -/
theorem lookupWord_of_not_mem : ∀ {rw : List (ℕ × Word)} {e : ℕ}, e ∉ rw.map Prod.fst → lookupWord rw e = []
  | [], _, _ => rfl
  | p :: rw, e, h => by
      rw [lookupWord_cons]
      have hne : p.1 ≠ e := fun he => h (he ▸ List.mem_cons_self)
      simp only [hne, ↓reduceIte]
      exact lookupWord_of_not_mem fun h' => h (List.mem_cons_of_mem _ h')

/-- **The starts of named words on one ribbon are the positions of its word, in order.** -/
theorem seedStarts_filter : ∀ (rw : List (ℕ × Word)), (rw.map Prod.fst).Nodup → ∀ e : ℕ,
    (seedStarts rw).filter (fun s => s.1 = e) = (List.range (lookupWord rw e).length).map fun j => (e,j)
  | [], _, e => by simp [seedStarts, lookupWord]
  | p :: rw, nd, e => by
      have nd' : (rw.map Prod.fst).Nodup := (List.nodup_cons.mp nd).2
      have notIn : p.1 ∉ rw.map Prod.fst := (List.nodup_cons.mp nd).1
      have ih := seedStarts_filter rw nd' e
      have split : seedStarts (p :: rw) = (List.range p.2.length).map (fun j => (p.1,j)) ++ seedStarts rw := by
        simp [seedStarts]
      rw [split, List.filter_append]
      by_cases hp : p.1 = e
      · subst hp
        have none : (seedStarts rw).filter (fun s => s.1 = p.1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro s hs hse
          obtain ⟨q,hq,j,_,rfl⟩ := mem_seedStarts.mp hs
          exact notIn (List.mem_map.mpr ⟨q,hq,of_decide_eq_true hse⟩)
        rw [none, List.append_nil, List.filter_eq_self.mpr (by simp), lookupWord_cons]
        simp
      · have all : ((List.range p.2.length).map fun j => (p.1,j)).filter (fun s => s.1 = e) = [] := by
          rw [List.filter_eq_nil_iff]
          intro s hs hse
          obtain ⟨j,-,rfl⟩ := List.mem_map.mp hs
          exact hp (of_decide_eq_true hse)
        rw [all, List.nil_append, ih, lookupWord_cons]
        simp only [hp, ↓reduceIte]

/-- **The starts of the seed are named by its record** (the entrance continuations). -/
theorem SeedPlan.seed_startsNamed (S : SeedPlan) :
    ∀ st ∈ (S.state T E seedName).strands, st.1 ∈ recordNames (S.state T E seedName).wiring := by
  intro st hst
  obtain ⟨p,hp,j,_,rfl⟩ := mem_seedStarts.mp hst
  refine S.seed_entranceNames T E p.1 ?_
  have hn := S.ribbonNames_eq T E seedName
  simp only [Macro.ribbonNames] at hn
  show p.1 ∈ (S.macro T E seedName).2.1.map Prod.fst
  rw [hn]
  exact List.mem_map_of_mem hp

/-- **The starts of the seed are the positions of its words** (for Lemma 14.13). -/
theorem SeedPlan.seed_startsOf (S : SeedPlan) (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    (S.state T E seedName).StartsOf (entranceWords (S.state T E seedName)) := by
  intro e
  have nd := S.ribbons_nodup T E seedName inj darts
  have hn := S.ribbonNames_eq T E seedName
  simp only [Macro.ribbonNames] at hn
  have lhs : (startsLabelled (S.state T E seedName).strands e).map Prod.snd =
      (List.range (lookupWord (S.ribbonWords T E seedName) e).length).map fun j => (e,j) := by
    unfold startsLabelled
    rw [List.map_map]
    show ((seedStarts (S.ribbonWords T E seedName)).filter fun s => s.1 = e).map _ = _
    rw [seedStarts_filter _ nd e]
    simp [Function.comp_def]
  have word : entranceWords (S.state T E seedName) e = lookupWord (S.ribbonWords T E seedName) e := by
    unfold entranceWords
    by_cases he : e ∈ (S.state T E seedName).1.2.1.map Prod.fst
    · have he' : e ∈ (S.ribbonWords T E seedName).map Prod.fst := by rw [← hn]; exact he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he'
      simp only [he, ↓reduceIte]
      rw [lookupWord_of_mem _ nd q hq]
      exact S.word_of_mem T E seedName inj darts states hq
    · have he' : e ∉ (S.ribbonWords T E seedName).map Prod.fst := by rw [← hn]; exact he
      simp only [he, ↓reduceIte]
      exact (lookupWord_of_not_mem he').symm
  rw [lhs]
  unfold entranceLabel
  rw [word, List.map_map]
  apply List.ext_getElem <;> simp

variable (shoreBit : Input D → ℕ → Bool) (x : Input D) (well : (board D x).WellFormed)
  (state : PublicExteriorSite (seedGraph x) → ℕ)

set_option maxHeartbeats 1000000 in
/-- **The seed state writes the live map at the clock `0`** (for Lemma 14.13). -/
theorem seed_shape (qne : (T.q : K') ≠ 0) (states : ∀ u, state u < E.fieldCount (shoreSide u))
    (grades : ∀ u, E.grade (shoreSide u) (state u) = gradeOf E.N (siteBlacks x u).length)
    (hshore : ∀ d, d < (board D x).dartCount → shoreBit x d = dartShore x d)
    (fixedOld : ∀ w < E.fixedWords.length, ∀ a ∈ E.fixedWords.word w, a.1 ∈ T.oldLetters)
    (zBased : ∀ s n, n < E.fieldCount s → PathChain T.letterPath 1 (E.zword s n)) :
    Shape T ((seedPlanOf x well seedName state).state T E seedName) (liveMapAt shoreBit x 0)
      ((seedPlanOf x well seedName state).state T E seedName) (seedPlanOf x well seedName state).hin
      (seedLegs x state) [] (seedPhysical T E shoreBit x well state)
      ((seedPlanOf x well seedName state).oldNodes T E seedName) := by
  set S := seedPlanOf x well seedName state
  set M := liveMapAt shoreBit x 0
  have live := seed_live x
  have nd := seedPlanOf_darts_nodup x well seedName state live
  have cyc := seedPlanOf_cycles x well seedName state live
  have pairing := seedPlanOf_pairing x well seedName state live
  have statesV : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore := by
    intro v hv
    obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    exact states u
  have good := seedPlanOf_good T E x well state qne states grades
  have nameEq : ∀ i ∈ M.blackDarts, M.name i = i := fun i hi => by
    obtain ⟨h,_⟩ := (zero_mem_blackDarts shoreBit x i).mp hi
    exact liveMapAt_zero_name shoreBit x i h
  have letterEq : ∀ v ∈ S.verts, ∀ i ∈ v.darts, M.letter T.L i = T.L.strand v.shore := fun v hv i hi => by
    have sh : M.shore i = v.shore := seed_shore_dart shoreBit x well state hshore hv hi
    simp only [LiveMap.letter,sh,PhysicalLabels.strand]
  have physPorts : ∀ i ∈ M.blackDarts, ∀ u ∈ seedPhys T E shoreBit x well state i, u ∈ seedPhysical T E shoreBit x well state :=
    fun i hi u hu => List.mem_flatMap.mpr ⟨i,hi,hu⟩
  have blackOf : ∀ v ∈ S.verts, ∀ i ∈ v.darts, i ∈ M.blackDarts := fun v hv i hi =>
    (seed_mem_allDarts shoreBit x well state i).mp (List.mem_flatMap.mpr ⟨v,hv,hi⟩)
  refine ⟨S.macro_wellFormed T E seedName seedName_inj nd _ cyc pairing statesV,
    seed_isPlaneDrawing T E x well state,seed_nodes_perm T E shoreBit x well state hshore,
    fun i hi => ?_,fun i hi => ?_,fun u hu => ?_,fun u hu hl => ?_,fun u hu r hr => ?_,
    S.seed_letters T E seedName seedName_inj nd statesV,S.seed_oldPorts T E good pairing,S.seed_oldBased T E seedName seedName_inj nd statesV,
    S.seed_entranceNames T E,fun p hp => by simp [SeedPlan.state,MacroState.probes] at hp,
    fun p hp => by simp [SeedPlan.state,MacroState.probes] at hp,
    seed_wiringWellFormed T E S,S.seed_startsNamed T E,S.seed_opposite T E seedName seedName_inj nd pairing statesV,
      ⟨entranceWords _,fun _ _ => rfl,S.seed_startsOf T E seedName_inj nd statesV,
        (S.seed_replays T E seedName seedName_inj nd statesV).replaysOld T.oldLetters⟩,?_⟩
  · -- the legs
    obtain ⟨v,hv,hiv⟩ := seed_blackDart_vert shoreBit x well state hi
    rw [nameEq i hi,letterEq v hv i hiv]
    exact good.wLeg v hv i hiv
  · -- the host ribbons
    obtain ⟨v,hv,hiv⟩ := seed_blackDart_vert shoreBit x well state hi
    rw [nameEq i hi]
    exact (good.wHost v hv).2 i hiv
  · -- old nodes are nodes of the record
    obtain ⟨r,hu1,within,labels,_⟩ := oldNodes_recipe T E S u hu
    refine Or.inr ⟨r,hu1,fun l hl => ?_,fun w hw a ha => Or.inl ?_⟩
    · exact T.mem_recordLabels_of_old (labels l hl)
    · have wlt := Expr.addresses_lt r within w hw
      have : (S.macro T E seedName).1.word w = E.fixedWords.word w := by
        simp only [SeedPlan.macro,seedProgram]
        exact WordProgram.word_append _ _ wlt
      have ha' : a ∈ (S.macro T E seedName).1.word w := ha
      rw [this] at ha'
      exact fixedOld w wlt a ha'
  · -- no coupon among the old nodes
    obtain ⟨r,hu1,_⟩ := oldNodes_recipe T E S u hu
    obtain ⟨l,hl⟩ := hl
    rw [hu1] at hl
    cases hl
  · -- the normal form over the seed program
    obtain ⟨r',hu1,within,_,normal⟩ := oldNodes_recipe T E S u hu
    have er : r' = r := Sum.inr.inj (hu1.symm.trans hr)
    rw [← er]
    exact (ownerNormalForm_append T E.fixedWords _ r' within normal).ownerForm
  · -- the physical material
    obtain ⟨rf,f₁,f₂,f₃,f₄⟩ := seed_faces shoreBit x well state T E seedName_inj statesV
    refine ⟨seedRoot x well state,seedStem x well state,seedFringe T E x well state,
      fun i => (seedFringe T E x well state i).map HostItem.leaf,[],rf,
      { ends := fun i hi => ?_
        copyLegs := fun v hv => seed_legs_perm shoreBit x well state hv
        copy_rot := fun v hv => seed_copyRot shoreBit x well state hv
        leafItems := fun i _ => filterMap_leaf_map_leaf _
        paths := fun i hi => (hostPathI_map_leaf _ _ _).mpr (seed_hostPath T E shoreBit x well state hi)
        passClosed := by
          simp only [filterMap_opens_map_leaf,filterMap_closes_map_leaf,flatMap_fun_nil]; exact List.Perm.refl _
        passFaces := fun i _ j _ g hg => by simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
        passWords := fun i _ g hg => by simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
        roots := by simp
        phys := by
          simp only [seedPhysical,List.flatMap_nil,List.append_nil,filterMap_opens_map_leaf,flatMap_fun_nil,
            List.map_nil]; exact List.Perm.refl _
        graftWords := by simp
        graftShores := by simp
        graftLegs := by simp
        chains := fun i hi => seed_chainWords T E shoreBit x well state qne states grades hshore hi
        leaves := fun i hi => seed_fringeWords T E shoreBit x well state qne states grades zBased hi
        stemOld := fun i hi j hj f hf y hy => ?_
        stemYs := fun i hi => ?_
        stemsApart := fun i hi j hj vne y hy => ?_
        leafOlds := ?_
        hostOutWord := fun i hi f hf => ?_
        faceDarts := f₁
        faceOld := f₂
        faceLeaves := f₃
        faceStems := f₄
        faceGrafts := fun _ _ g hg => absurd hg List.not_mem_nil }⟩
    · rw [nameEq i hi]
      unfold seedRoot seedStem
      split_ifs <;> simp [linkEnd,legName,seedName]
    · unfold seedFringe at hf
      split_ifs at hf
      · simp only [List.mem_singleton] at hf
        subst hf
        unfold seedStem at hy
        split_ifs at hy
        · simp at hy
        · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hy
          simp only [List.flatMap_nil,List.mem_cons,List.not_mem_nil,or_false]
          rcases hy with rfl | rfl
          · intro e
            exact absurd (seedName_inj 2 i 6 j (by norm_num) (by norm_num) e).1 (by norm_num)
          · intro e
            exact absurd (seedName_inj 0 i 6 j (by norm_num) (by norm_num) e).1 (by norm_num)
      · simp at hf
    · unfold seedStem
      split_ifs
      · simp
      · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nodup_cons,List.mem_singleton,
          List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true]
        intro e
        exact absurd (seedName_inj 2 i 0 i (by norm_num) (by norm_num) e).1 (by norm_num)
    · have ij : i ≠ j := fun e => vne (e ▸ rfl)
      unfold seedStem at hy ⊢
      split_ifs at hy ⊢ <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
        List.not_mem_nil,or_false] at hy ⊢
      all_goals
        rcases hy with rfl | rfl <;> intro h <;> rcases h with h | h <;>
          exact ij (seedName_inj _ _ _ _ (by norm_num) (by norm_num) h).2
    · -- the old ribbons of the fringe leaves
      refine List.nodup_flatMap.mpr ⟨fun i _ => ?_,(zero_blackDarts_nodup shoreBit x).imp fun {i j} ne => ?_⟩
      · unfold seedFringe
        split_ifs <;> simp
      · intro y hyi hyj
        beta_reduce at hyi hyj
        unfold seedFringe at hyi hyj
        split_ifs at hyi hyj <;> simp at hyi hyj
        subst hyi
        exact ne (seedName_inj 6 i 6 j (by norm_num) (by norm_num) hyj).2
    · -- the host ribbon leaving the fringe leaf
      unfold seedFringe at hf
      split_ifs at hf with first
      · simp only [List.mem_singleton] at hf
        subst hf
        obtain ⟨v,hv,hiv⟩ := seed_blackDart_vert shoreBit x well state hi
        have isF : i = v.first := by
          rcases List.mem_cons.mp hiv with h | h
          · exact h
          · have := S.isFirst_rest nd v hv i h
            simp only [S] at this
            rw [this] at first
            exact absurd first Bool.false_ne_true
        subst isF
        exact (good.wHost v hv).1
      · simp at hf

end SymPlGH.Record.Direct
