module

public import SymPlGH.Even.Direct.Seed.SeedFieldedValue
public import SymPlGH.Even.Direct.Seed.SeedMacro

/-!
# The value of the seed state

Lemmas 14.3 and 14.23: the
ribbons of the seed drawing are those of the vertex gadgets (`SeedPlan.ribbonNames_perm`), so the
value of the seed state is the contraction of the seed drawing over its ribbons
(`SeedPlan.state_denote`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- The ribbons of a tail are its drops and its internal ribbons. -/
theorem tailRibbons_perm (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ),
    ((tailRibbons T E nm s g d ds).map Prod.fst).Perm (tailDrops nm d ds ++ tailInternal nm d ds)
  | g, d, [] => by simp [tailRibbons,tailDrops,tailInternal]
  | g, d, e :: rest => by
      have ih := tailRibbons_perm s (predGrade E.N g) e rest
      rw [← Multiset.coe_eq_coe] at ih ⊢
      simp only [tailRibbons,tailDrops,tailInternal,List.map_cons,← Multiset.cons_coe,← Multiset.coe_add,
        ← Multiset.singleton_add] at ih ⊢
      rw [ih]
      abel

/-- The ribbons of a vertex gadget. -/
theorem gadgetRibbons_perm (v : SeedVertex) :
    ((gadgetRibbons T E nm v).map Prod.fst).Perm
      (v.rest.map (nm 4) ++ ((nm 7 v.first :: v.rest.map (nm 8)) ++ tailDrops nm v.first v.rest) ++
        gadgetInternal nm v.first v.rest) := by
  have tail := tailRibbons_perm T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest
  rw [← Multiset.coe_eq_coe] at tail ⊢
  simp only [gadgetRibbons,gadgetInternal,SeedVertex.darts,List.map_append,List.map_cons,List.map_map,
    List.map_nil,Function.comp_def,← Multiset.cons_coe,← Multiset.coe_add,← Multiset.singleton_add] at tail ⊢
  rw [tail]
  abel

/-- **The ribbons of the seed drawing** are the ribbons of its gadgets. -/
theorem SeedPlan.ribbonNames_perm (S : SeedPlan) :
    ((S.ribbonWords T E nm).map Prod.fst).Perm (S.ribbons nm) := by
  unfold SeedPlan.ribbonWords SeedPlan.ribbons SeedPlan.shared SeedPlan.legs SeedPlan.hostsOut SeedPlan.drops
    SeedPlan.internals
  generalize S.verts = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have one := gadgetRibbons_perm T E nm v
      rw [← Multiset.coe_eq_coe] at ih one ⊢
      simp only [List.flatMap_cons,List.map_append,← Multiset.coe_add] at ih one ⊢
      rw [one,ih]
      abel

/-- **The value of the seed state** is the contraction of the seed drawing over its ribbons. -/
theorem SeedPlan.state_denote (S : SeedPlan) (nd : ((S.ribbonWords T E nm).map Prod.fst).Nodup) :
    stateDenote T.alphabet (S.state T E nm) =
      sumCol T.alphabet.dim (macroWord (S.macro T E nm)) (S.ribbons nm)
        (fun c => ((S.nodes T E nm).map (vertexTensor T.alphabet (seedProgram T E) (macroWord (S.macro T E nm)) c)).prod)
        (fun _ => []) := by
  show sumCol T.alphabet.dim (macroWord (S.macro T E nm)) ((S.macro T E nm).2.1.map Prod.fst)
    (fun c => ((S.macro T E nm).2.2.map (vertexTensor T.alphabet (S.macro T E nm).1 (macroWord (S.macro T E nm)) c)).prod)
    (fun _ => []) = _
  have names : ((S.macro T E nm).2.1.map Prod.fst) = (S.ribbonWords T E nm).map Prod.fst := by
    simp [SeedPlan.macro,List.map_map,Function.comp_def]
  rw [names]
  exact sumCol_perm _ _ (S.ribbonNames_perm T E nm) nd _ _

/-- The predecessor grade of a positive grade is positive. -/
theorem predGrade_pos (N g : ℕ) (pos : 0 < N) (hg : 1 ≤ g) : 1 ≤ predGrade N g := by
  unfold predGrade; split_ifs <;> omega

/-- The predecessor grade of a grade at most `N` is at most `N`. -/
theorem predGrade_le (N g : ℕ) (hg : g ≤ N) : predGrade N g ≤ N := by
  unfold predGrade; split_ifs <;> omega

/-- The strand words are seed words. -/
theorem strand_mem_seedWordList (s : Bool) : [(T.L.strand s,false)] ∈ seedWordList T E := by
  cases s <;> simp [seedWordList]

/-- The host word is a seed word. -/
theorem host_mem_seedWordList : [(T.L.host,false)] ∈ seedWordList T E := by
  simp [seedWordList]

/-- The strand words of grades in range are seed words. -/
theorem str_mem_seedWordList (s : Bool) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ E.N) : E.str s j ∈ seedWordList T E := by
  have : E.str s j ∈ (List.range E.N).map fun j => E.str s (j + 1) :=
    List.mem_map.mpr ⟨j - 1,List.mem_range.mpr (by omega),by congr 1; omega⟩
  cases s <;> simp only [seedWordList,List.mem_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] <;> tauto

/-- The field words are seed words. -/
theorem zword_mem_seedWordList (s : Bool) (n : ℕ) (hn : n < E.fieldCount s) : E.zword s n ∈ seedWordList T E := by
  have : E.zword s n ∈ (List.range (E.fieldCount s)).map fun n => E.zword s n :=
    List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩
  cases s <;> simp only [seedWordList,List.mem_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] <;> tauto

/-- The words of the tail ribbons are seed words. -/
theorem tailRibbons_words (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ), 1 ≤ g → g ≤ E.N →
    ∀ p ∈ tailRibbons T E nm s g d ds, p.2 ∈ seedWordList T E
  | g, d, [], h1, h2, p, hp => by
      simp only [tailRibbons,List.mem_singleton] at hp
      subst hp
      exact str_mem_seedWordList T E s g h1 h2
  | g, d, e :: rest, h1, h2, p, hp => by
      simp only [tailRibbons,List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · exact str_mem_seedWordList T E s g h1 h2
      · exact str_mem_seedWordList T E s 1 le_rfl (by have := E.N_pos; omega)
      · exact str_mem_seedWordList T E s _ (predGrade_pos _ _ E.N_pos h1) (predGrade_le _ _ h2)
      · exact tailRibbons_words s _ e rest (predGrade_pos _ _ E.N_pos h1) (predGrade_le _ _ h2) p hp

/-- The tail words hold when the tail ribbons carry their words. -/
theorem tailWords_of (W : ℕ → Word) (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ),
    (∀ p ∈ tailRibbons T E nm s g d ds, W p.1 = p.2) →
    (∀ e ∈ ds, W (nm 3 e) = [(T.L.strand s,false)] ∧ W (nm 4 e) = [(T.L.strand s,false)]) →
    TailWords T E s nm W g d ds
  | g, d, [], hw, _ => hw (nm 0 d,E.str s g) (by simp [tailRibbons])
  | g, d, e :: rest, hw, hs => by
      have m : ∀ p ∈ tailRibbons T E nm s (predGrade E.N g) e rest, p ∈ tailRibbons T E nm s g d (e :: rest) :=
        fun p hp => by
          simp only [tailRibbons,List.mem_cons]
          exact Or.inr (Or.inr (Or.inr hp))
      exact ⟨hw (nm 0 d,E.str s g) (by simp [tailRibbons]),hw (nm 1 d,E.str s 1) (by simp [tailRibbons]),
        hw (nm 2 e,E.str s (predGrade E.N g)) (by simp [tailRibbons]),
        (hs e List.mem_cons_self).1,(hs e List.mem_cons_self).2,
        tailWords_of W s _ e rest (fun p hp => hw p (m p hp)) fun e' he' => hs e' (List.mem_cons_of_mem _ he')⟩

/-- The leg of a dart of a vertex is a gadget ribbon with the strand word. -/
theorem mem_gadgetRibbons_leg (v : SeedVertex) {d : ℕ} (hd : d ∈ v.darts) :
    (nm 4 d,[(T.L.strand v.shore,false)]) ∈ gadgetRibbons T E nm v :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun d => (nm 4 d,[(T.L.strand v.shore,false)])) hd))))

/-- The host output of a dart of a vertex is a gadget ribbon with the host word. -/
theorem mem_gadgetRibbons_host (v : SeedVertex) {d : ℕ} (hd : d ∈ v.darts) :
    (nm 8 d,[(T.L.host,false)]) ∈ gadgetRibbons T E nm v :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun d => (nm 8 d,[(T.L.host,false)])) hd))))

/-- The middle ribbons of a vertex are gadget ribbons. -/
theorem mem_gadgetRibbons_mid (v : SeedVertex) {p : ℕ × Word}
    (hp : p ∈ [(nm 7 v.first,[(T.L.host,false)]),(nm 5 v.first,[(T.L.strand v.shore,false)]),
      (nm 6 v.first,E.zword v.shore v.state)]) : p ∈ gadgetRibbons T E nm v :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))

/-- The root of a later dart is a gadget ribbon with the strand word. -/
theorem mem_gadgetRibbons_root (v : SeedVertex) {d : ℕ} (hd : d ∈ v.rest) :
    (nm 3 d,[(T.L.strand v.shore,false)]) ∈ gadgetRibbons T E nm v :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun d => (nm 3 d,[(T.L.strand v.shore,false)])) hd))

/-- The tail ribbons of a vertex are gadget ribbons. -/
theorem mem_gadgetRibbons_tail (v : SeedVertex) {p : ℕ × Word}
    (hp : p ∈ tailRibbons T E nm v.shore (gradeOf E.N (v.rest.length + 1)) v.first v.rest) :
    p ∈ gadgetRibbons T E nm v :=
  List.mem_append_right _ hp

/-- **The seed drawing of a good plan is good for its own words** (for Lemma 14.13): every ribbon reads the
word it is written with. -/
theorem SeedPlan.good_macro (S : SeedPlan) (qne : (T.q : K') ≠ 0) (inj : NamesInj nm)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (hinShared : ∀ v ∈ S.verts, S.hin v.first ∈ S.hostsOut nm ∧ ∀ d ∈ v.rest, S.hin d ∈ S.hostsOut nm)
    (edgesDrops : ∀ e ∈ S.edges, S.dropOf nm e.1 ∈ S.drops nm ∧ S.dropOf nm e.2 ∈ S.drops nm)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore)
    (grades : ∀ v ∈ S.verts, E.grade v.shore v.state = gradeOf E.N (v.rest.length + 1)) :
    S.Good T E nm (macroWord (S.macro T E nm)) := by
  have ribNd : (S.ribbons nm).Nodup :=
    List.nodup_append.mpr ⟨S.shared_nodup nm inj darts,S.internals_nodup nm inj darts,
      fun a ha b hb e => S.shared_not_internal nm inj darts ha (e ▸ hb)⟩
  have nd : ((S.ribbonWords T E nm).map Prod.fst).Nodup := (S.ribbonNames_perm T E nm).nodup_iff.mpr ribNd
  have words : ∀ v ∈ S.verts, ∀ p ∈ gadgetRibbons T E nm v, p.2 ∈ seedWordList T E := by
    intro v hv p hp
    simp only [gadgetRibbons,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with ((((⟨d,_,rfl⟩ | ⟨d,_,rfl⟩) | (rfl | rfl | rfl)) | ⟨d,_,rfl⟩) | hp)
    · exact strand_mem_seedWordList T E _
    · exact host_mem_seedWordList T E
    · exact host_mem_seedWordList T E
    · exact strand_mem_seedWordList T E _
    · exact zword_mem_seedWordList T E _ _ (states v hv)
    · exact strand_mem_seedWordList T E _
    · exact tailRibbons_words T E nm _ _ _ _ (gradeOf_pos _ _) (gradeOf_le _ _ E.N_pos) p hp
  have hw : ∀ v ∈ S.verts, ∀ p ∈ gadgetRibbons T E nm v, macroWord (S.macro T E nm) p.1 = p.2 :=
    fun v hv p hp => macroWord_seed T E nm S nd (List.mem_flatMap.mpr ⟨v,hv,hp⟩) (words v hv p hp)
  refine ⟨qne,inj,darts,hinShared,edgesDrops,states,fun v hv d hd => hw v hv _ (mem_gadgetRibbons_leg T E nm v hd),
    fun v hv => ⟨hw v hv (nm 7 v.first,[(T.L.host,false)]) (mem_gadgetRibbons_mid T E nm v (by simp)),
      fun d hd => hw v hv _ (mem_gadgetRibbons_host T E nm v hd)⟩,
    fun v hv => hw v hv (nm 5 v.first,[(T.L.strand v.shore,false)]) (mem_gadgetRibbons_mid T E nm v (by simp)),
    fun v hv => hw v hv (nm 6 v.first,E.zword v.shore v.state) (mem_gadgetRibbons_mid T E nm v (by simp)),grades,fun v hv => ?_⟩
  refine tailWords_of T E nm _ v.shore _ _ _ (fun p hp => hw v hv p (mem_gadgetRibbons_tail T E nm v hp))
    fun e he => ⟨hw v hv _ (mem_gadgetRibbons_root T E nm v he),
      hw v hv _ (mem_gadgetRibbons_leg T E nm v (List.mem_cons_of_mem _ he))⟩

section Input

open SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

omit [StarRing K'] in
/-- The host input of a dart is the host output of its face predecessor. -/
theorem seed_hin (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)
    (d : ℕ) : (seedPlanOf x well nm state).hin d = (seedPlanOf x well nm state).hout nm (facePred (board D x) well d) :=
  rfl

/-- The face predecessor of a dart is black. -/
theorem facePred_black (x : Input D) (well : (board D x).WellFormed) {d : ℕ} (h : d < (board D x).dartCount)
    (black : computedCheckerboardBit (board D x) ⟨d,h⟩ = true) :
    computedCheckerboardBit (board D x) ⟨facePred (board D x) well d,facePred_lt (board D x) well h⟩ = true := by
  have h' := facePred_lt (board D x) well h
  have e1 := faceNext_eq x h'
  have e2 : (⟨faceNext (board D x) (facePred (board D x) well d),faceNext_lt (board D x) h'⟩ :
      Fin (board D x).dartCount) = ⟨d,h⟩ := Fin.ext (faceNext_facePred (board D x) well d h)
  rw [← black_face x,← e1,e2]
  exact black

omit [StarRing K'] in
/-- Every vertex of the seed plan is the seed vertex of a site. -/
theorem mem_seedPlanOf_verts (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)
    {v : SeedVertex} (hv : v ∈ (seedPlanOf x well nm state).verts) :
    ∃ u : PublicExteriorSite (seedGraph x), v = seedVertexOf x state u := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨u,rfl⟩

/-- **The seed plan of an input is good for the words of its drawing.** -/
theorem seedPlanOf_good (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)
    (qne : (T.q : K') ≠ 0) (states : ∀ u, state u < E.fieldCount (shoreSide u))
    (grades : ∀ u, E.grade (shoreSide u) (state u) = gradeOf E.N (siteBlacks x u).length) :
    (seedPlanOf x well seedName state).Good T E seedName
      (macroWord ((seedPlanOf x well seedName state).macro T E seedName)) := by
  set S := seedPlanOf x well seedName state
  have live := seed_live x
  have darts := seedPlanOf_darts_nodup x well seedName state live
  have mem := mem_allDarts_seed x well seedName state live
  have hostIn : ∀ d ∈ S.allDarts, S.hin d ∈ S.hostsOut seedName := by
    intro d hd
    obtain ⟨h,black⟩ := (mem d).mp hd
    rw [seed_hin,S.hostsOut_eq darts]
    exact List.mem_map_of_mem ((mem _).mpr ⟨facePred_lt (board D x) well h,facePred_black x well h black⟩)
  refine S.good_macro T E seedName qne seedName_inj darts (fun v hv => ⟨hostIn _ ?_,fun d hd => hostIn d ?_⟩)
    (fun e he => ?_) (fun v hv => ?_) (fun v hv => ?_)
  · exact List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_self⟩
  · exact List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_of_mem _ hd⟩
  · have pairing := seedPlanOf_pairing x well seedName state live
    have m1 := pairing.perm.subset (List.mem_flatMap.mpr ⟨e,he,List.mem_cons_self⟩)
    have m2 := pairing.perm.subset (List.mem_flatMap.mpr ⟨e,he,List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rw [S.drops_eq darts]
    exact ⟨List.mem_map_of_mem m1,List.mem_map_of_mem m2⟩
  · obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    exact states u
  · obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    have len : (seedVertexOf x state u).darts.length = (siteBlacks x u).length := by
      rw [seedVertexOf_darts x state u (live u)]
    simp only [SeedVertex.darts,List.length_cons] at len
    rw [len]
    exact grades u

/-- **The value of the seed state of an input** (Lemmas 14.3 and 14.34 at the clock `0`): with the
block of the table the block of the datum and the vertex state of every site its field marks up to
the scalar `λ_v`, the seed state has the value `ι(∏_v c_v λ_v⁻¹ · ∏_e κ_e) · ι(fieldedValue)`. -/
theorem seed_state_value {ι : D.presentation.field.K →+* K'} {block : ℕ → ℕ → D.presentation.field.K}
    {field : Bool → ℕ → ℕ → D.presentation.field.K} (E : EntranceCoupons T ι block field)
    (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)
    (qne : (T.q : K') ≠ 0) (states : ∀ u, state u < E.fieldCount (shoreSide u))
    (grades : ∀ u, E.grade (shoreSide u) (state u) = gradeOf E.N (siteBlacks x u).length) (hq : T.q = q)
    (hblock : ∀ a b (ha : a < q) (hb : b < q), block a b = D.presentation.block ⟨a,ha⟩ ⟨b,hb⟩)
    (lam : PublicExteriorSite (seedGraph x) → D.presentation.field.K) (hlam : ∀ v, lam v ≠ 0)
    (hstate : ∀ v (c : Fin q), siteMarks x v c = lam v * field (shoreSide v) (state v) c.val) :
    stateDenote T.alphabet ((seedPlanOf x well seedName state).state T E seedName) =
      ι ((∏ v, E.vconst (shoreSide v) (state v) * (lam v)⁻¹) * ∏ e, edgeScaleF E.econst x e) *
        ι (fieldedValue D.presentation x.val.val.val.val) := by
  set S := seedPlanOf x well seedName state
  have darts := seedPlanOf_darts_nodup x well seedName state (seed_live x)
  have ribNd : (S.ribbons seedName).Nodup :=
    List.nodup_append.mpr ⟨S.shared_nodup seedName seedName_inj darts,S.internals_nodup seedName seedName_inj darts,
      fun a ha b hb e => S.shared_not_internal seedName seedName_inj darts ha (e ▸ hb)⟩
  rw [S.state_denote T E seedName ((S.ribbonNames_perm T E seedName).nodup_iff.mpr ribNd)]
  exact seed_value_fielded x well seedName state (seed_live x) (seedPlanOf_good T E x well state qne states grades)
    (spellAll E.fixedWords.length (seedWordList T E)) rfl (fun _ => []) hq hblock lam hlam hstate

/-- The field marks of a site, as indices into the field list of its shore. -/
def siteMarkList (x : Input D) : PublicExteriorSite (seedGraph x) → List ℕ :=
  Sum.elim (fun i => (x.val.val.val.val.leftMarks i).map Fin.val) (fun i => (x.val.val.val.val.rightMarks i).map Fin.val)

end Input

end SymPlGH.Record.Direct
