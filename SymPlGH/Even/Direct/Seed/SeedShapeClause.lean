module

public import SymPlGH.Even.Direct.Seed.SeedShapeWitness
public import SymPlGH.Even.Direct.Seed.SeedShapeWords

/-!
# The physical material of the seed state

Lemmas 14.3 and 14.23: at the clock `0` the stem of the first black dart of a
site is empty and its fringe is the fringe leaf of the vertex state; the stem of every further
black dart is one strip on the strings of the tail. The chains carry the strand letter and old
words based at the source one (`seed_chainWords`, `seed_fringeWords`), the host path after every
corner reaches the corner of the next black dart of its face (`seed_hostPath`), and the COPY legs
of a site are the roots of its corners (`seed_legs_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

section Tail

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The first piece of a tail carries the strand word of its grade. -/
theorem tailWords_head (s : Bool) (word : ℕ → Word) {g d : ℕ} {ds : List ℕ}
    (h : TailWords T E s nm word g d ds) : word (nm 0 d) = E.str s g := by
  cases ds with
  | nil => exact h
  | cons e rest => exact h.1

/-- The words of the stem of a further black dart: the root and the leg carry the strand letter,
the two strings of the strip carry one string of a grade in `{1, …, N}`. -/
theorem tailWords_rest (s : Bool) (word : ℕ → Word) : ∀ (g d : ℕ) (ds : List ℕ), 1 ≤ g → g ≤ E.N →
    TailWords T E s nm word g d ds → ∀ e ∈ ds, ∃ j, 1 ≤ j ∧ j ≤ E.N ∧ word (nm 0 e) = E.str s j ∧
      word (nm 2 e) = E.str s j ∧ word (nm 3 e) = [(T.L.strand s,false)] ∧ word (nm 4 e) = [(T.L.strand s,false)]
  | _, _, [], _, _, _, _, he => by simp at he
  | g, d, e :: rest, g1, gN, h, c, hc => by
      obtain ⟨_,_,h2,h3,h4,hrest⟩ := h
      have p1 := predGrade_pos E.N g E.N_pos g1
      have pN := predGrade_le E.N g gN
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨_,p1,pN,tailWords_head T E nm s word hrest,h2,h3,h4⟩
      · exact tailWords_rest s word _ e rest p1 pN hrest c hc

end Tail

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (shoreBit : Input D → ℕ → Bool)
  (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)

/-- Every black dart of the live map at clock zero is a dart of some vertex. -/
theorem seed_blackDart_vert {i : ℕ} (hi : i ∈ (liveMapAt shoreBit x 0).blackDarts) :
    ∃ v ∈ (seedPlanOf x well seedName state).verts, i ∈ v.darts := by
  have := (seed_mem_allDarts shoreBit x well state i).mpr hi
  exact List.mem_flatMap.mp this

/-- **The host path after every corner reaches the corner of the next black dart of its face.** -/
theorem seed_hostPath {i : ℕ} (hi : i ∈ (liveMapAt shoreBit x 0).blackDarts) :
    HostPath (hostName ((liveMapAt shoreBit x 0).name i)) (seedFringe T E x well state i)
      ((seedPlanOf x well seedName state).hin ((liveMapAt shoreBit x 0).face i)) := by
  set S := seedPlanOf x well seedName state
  obtain ⟨h,_⟩ := (zero_mem_blackDarts shoreBit x i).mp hi
  have face : (liveMapAt shoreBit x 0).face i = faceNext (board D x) i := by
    have := zero_face shoreBit x ⟨i,h⟩
    simp only at this
    rw [this]
    simp [faceNext,h]
  have link := (seedPlanOf_cycles x well seedName state (seed_live x)).link i
    ((seed_mem_allDarts shoreBit x well state i).mpr hi)
  rw [liveMapAt_zero_name shoreBit x i h,face,link]
  unfold seedFringe SeedPlan.hout
  by_cases first : S.isFirst i = true
  · simp only [S] at first
    simp [first,HostPath,hostName,seedName]
  · simp only [S] at first
    simp [first,HostPath,hostName,seedName]

variable (qne : (T.q : K') ≠ 0) (states : ∀ u, state u < E.fieldCount (shoreSide u))
  (grades : ∀ u, E.grade (shoreSide u) (state u) = gradeOf E.N (siteBlacks x u).length)
  (hshore : ∀ d, d < (board D x).dartCount → shoreBit x d = dartShore x d)

include qne grades hshore states in
/-- **The stems of the seed carry the strand letter and strings based at the source one.** -/
theorem seed_chainWords {i : ℕ} (hi : i ∈ (liveMapAt shoreBit x 0).blackDarts) :
    ChainWords (macroWord ((seedPlanOf x well seedName state).macro T E seedName)) T.oldLetters T.letterPath
      (T.L.strand ((liveMapAt shoreBit x 0).shore i)) (seedRoot x well state i) (seedStem x well state i) := by
  set S := seedPlanOf x well seedName state
  have good := seedPlanOf_good T E x well state qne states grades
  have nd := seedPlanOf_darts_nodup x well seedName state (seed_live x)
  obtain ⟨v,hv,hiv⟩ := seed_blackDart_vert shoreBit x well state hi
  rw [seed_shore_dart shoreBit x well state hshore hv hiv]
  rcases List.mem_cons.mp hiv with rfl | hrest
  · have first := S.isFirst_first v hv
    simp only [seedRoot,seedStem,S] at first ⊢
    simp only [first,ite_true,ChainWords,linkLegs,List.mem_singleton,forall_eq,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,and_true]
    exact good.wLeg v hv v.first List.mem_cons_self
  · have rest := S.isFirst_rest nd v hv i hrest
    obtain ⟨j,j1,jN,w0,w2,w3,w4⟩ := tailWords_rest T E seedName v.shore _ _ v.first v.rest (gradeOf_pos _ _)
      (gradeOf_le _ _ E.N_pos) (good.wTail v hv) i hrest
    simp only [seedRoot,seedStem,S] at rest ⊢
    simp only [rest,Bool.false_eq_true,ite_false,ChainWords,linkLegs,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    refine ⟨⟨w3,w4⟩,?_,fun a ha => E.strOld v.shore j a (w2 ▸ ha),w2 ▸ E.strBased v.shore j j1 jN⟩
    rw [w0,w2]

include qne grades states in
/-- **The fringe leaves of the seed**: the decoder of the vertex state, reading a strand leg with no
strips, and its input word of old letters based at the source one. -/
theorem seed_fringeWords (zBased : ∀ s n, n < E.fieldCount s → PathChain T.letterPath 1 (E.zword s n))
    {i : ℕ} (hi : i ∈ (liveMapAt shoreBit x 0).blackDarts) :
    ∀ f ∈ seedFringe T E x well state i, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord ((seedPlanOf x well seedName state).macro T E seedName)) T.oldLetters T.letterPath
        (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord ((seedPlanOf x well seedName state).macro T E seedName) f.input, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord ((seedPlanOf x well seedName state).macro T E seedName) f.input) := by
  set S := seedPlanOf x well seedName state
  have good := seedPlanOf_good T E x well state qne states grades
  intro f hf
  unfold seedFringe at hf
  split_ifs at hf with first
  · simp only [List.mem_singleton] at hf
    subst hf
    obtain ⟨v,hv,hiv⟩ := seed_blackDart_vert shoreBit x well state hi
    have nd := seedPlanOf_darts_nodup x well seedName state (seed_live x)
    have isF : i = v.first := by
      rcases List.mem_cons.mp hiv with h | h
      · exact h
      · have := S.isFirst_rest nd v hv i h
        simp only [S] at this
        rw [this] at first
        exact absurd first Bool.false_ne_true
    subst isF
    have dv := seedDartVert_of_mem x well state hv hiv
    obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    have st : (seedVertexOf x state u).state < E.fieldCount (seedVertexOf x state u).shore := states u
    simp only [dv]
    refine ⟨E.decMem _ _,by simp,⟨?_,by simp⟩,?_,?_⟩
    · simp only [linkLegs,List.mem_singleton,forall_eq]
      exact good.wDecLeg _ hv
    · rw [good.wDecIn _ hv]
      exact E.zOld _ _
    · rw [good.wDecIn _ hv]
      exact zBased _ _ st
  · simp at hf


set_option maxHeartbeats 1000000 in
/-- **The COPY legs of a site are the roots of its corners.** -/
theorem seed_legs_perm {v : ℕ} (hv : v ∈ (liveMapAt shoreBit x 0).vertexReps) :
    (seedLegs x state v).Perm (((liveMapAt shoreBit x 0).blackDarts.filter
      fun i => (liveMapAt shoreBit x 0).vertex i = v).map (seedRoot x well state)) := by
  obtain ⟨hvlt,vrep⟩ := (zero_mem_vertexReps shoreBit x v).mp hv
  have dv : seedDartVert x state v = seedVertexOf x state (publicBlockFaceHost (seedGraph x) ⟨v,hvlt⟩) := by
    simp [seedDartVert,hvlt]
  have nd := seedPlanOf_darts_nodup x well seedName state (seed_live x)
  generalize hu : publicBlockFaceHost (seedGraph x) ⟨v,hvlt⟩ = u at dv
  have hw : seedVertexOf x state u ∈ (seedPlanOf x well seedName state).verts := List.mem_map_of_mem (mem_seedSites x u)
  have first := (seedPlanOf x well seedName state).isFirst_first _ hw
  have h1 : seedRoot x well state (seedVertexOf x state u).first = seedName 4 (seedVertexOf x state u).first := by
    simp [seedRoot,first]
  have h2 : (seedVertexOf x state u).rest.map (seedRoot x well state) = (seedVertexOf x state u).rest.map (seedName 3) :=
    List.map_congr_left fun e he => by
      have := (seedPlanOf x well seedName state).isFirst_rest nd _ hw e he
      simp [seedRoot,this]
  have legsEq : seedLegs x state v = (seedVertexOf x state u).darts.map (seedRoot x well state) := by
    simp only [seedLegs,dv,SeedVertex.darts,List.map_cons,h1,h2]
  rw [legsEq]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ((List.nodup_flatMap.mp nd).1 _ hw)
    ((zero_blackDarts_nodup shoreBit x).filter _)).mpr fun i => ?_)
  rw [List.mem_filter,zero_mem_blackDarts]
  have darts : (seedVertexOf x state u).darts = siteBlacks x u := seedVertexOf_darts x state u (seed_live x u)
  rw [darts,mem_siteBlacks]
  constructor
  · rintro ⟨h,black,host⟩
    refine ⟨⟨h,black⟩,?_⟩
    have := zero_vertex_eq shoreBit x well ⟨v,hvlt⟩ ⟨i,h⟩ (host.trans hu.symm)
    simp only at this
    rw [this,vrep]
    simp
  · rintro ⟨⟨h,black⟩,hvx⟩
    refine ⟨h,black,?_⟩
    have hv' : (liveMapAt shoreBit x 0).vertex i = v := by simpa using hvx
    have := zero_vertex_host shoreBit x well ⟨i,h⟩
    have e : (⟨(liveMapAt shoreBit x 0).vertex (⟨i,h⟩ : Fin _).val,zero_vertex_lt shoreBit x well ⟨i,h⟩⟩ :
        Fin (board D x).dartCount) = ⟨v,hvlt⟩ := Fin.ext hv'
    rw [e,hu] at this
    exact this.symm

end SymPlGH.Record.Direct
