module

public import SymPlGH.Even.Direct.Seed.SeedGlobalValue

/-!
# The seed drawing: one colour per vertex

Lemma 14.3 (each `X_v` contributes one sum over a
colour `a_v` of `β^m f_v(a_v)`) and Lemma 14.34. With the conditions of
a good seed plan (`SeedPlan.Good`), the contraction of the seed drawing is a sum over one colour per
vertex of the product of the vertex terms (`gadgetTerm`) contracted over the shared ribbons
(`SeedPlan.value_sigma`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ) (S : SeedPlan) (ws : WordProgram) (word : ℕ → Word)

/-- **A good seed plan** for the words `word`: injective names, distinct darts, host ribbons of
the corners among the written host ribbons, edges on dropped letters, normalized states in range,
and the words of the ribbons of every gadget and of the shared ribbons. -/
structure SeedPlan.Good : Prop where
  qne : (T.q : K') ≠ 0
  inj : NamesInj nm
  darts : (S.verts.flatMap SeedVertex.darts).Nodup
  hinShared : ∀ v ∈ S.verts, S.hin v.first ∈ S.hostsOut nm ∧ ∀ d ∈ v.rest, S.hin d ∈ S.hostsOut nm
  edgesDrops : ∀ e ∈ S.edges, S.dropOf nm e.1 ∈ S.drops nm ∧ S.dropOf nm e.2 ∈ S.drops nm
  states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore
  wLeg : ∀ v ∈ S.verts, ∀ d ∈ v.darts, word (nm 4 d) = [(T.L.strand v.shore,false)]
  wHost : ∀ v ∈ S.verts, word (nm 7 v.first) = [(T.L.host,false)] ∧ ∀ d ∈ v.darts, word (nm 8 d) = [(T.L.host,false)]
  wDecLeg : ∀ v ∈ S.verts, word (nm 5 v.first) = [(T.L.strand v.shore,false)]
  wDecIn : ∀ v ∈ S.verts, word (nm 6 v.first) = E.zword v.shore v.state
  grades : ∀ v ∈ S.verts, E.grade v.shore v.state = gradeOf E.N (v.rest.length + 1)
  wTail : ∀ v ∈ S.verts, TailWords T E v.shore nm word (gradeOf E.N (v.rest.length + 1)) v.first v.rest

/-- The term of a vertex at the colour `x`: the vertex constant, the state, the gauge, the corner
of the first dart with the fringe leaf, the legs of the other corners and the dropped letters
(`gadget_value`). -/
def SeedPlan.gadgetTerm (v : SeedVertex) (x : ℕ) (c : ℕ → List ℕ) : K' :=
  ι (E.vconst v.shore v.state) * ι (field v.shore v.state x) *
    E.gauge v.shore x ^ (gradeOf E.N (v.rest.length + 1)) *
    cornerIn T v.shore x ((c (S.hin v.first)).headD 0) * cornerOut T v.shore x ((c (nm 7 v.first)).headD 0) *
    ((v.rest.map fun e => if c (nm 4 e) = [x] then (1 : K') else 0).prod *
      ((tailDrops nm v.first v.rest).map fun r => E.vec v.shore 1 x (c r)).prod)

/-- The drops of a tail carry the strand words of their grades. -/
theorem tailWords_drops (s : Bool) : ∀ (ds : List ℕ) (g d : ℕ), g = gradeOf E.N (ds.length + 1) →
    TailWords T E s nm word g d ds → ∀ r ∈ tailDrops nm d ds, word r = E.str s 1
  | [], g, d, hg, w, r, hr => by
      simp only [tailDrops,List.mem_singleton] at hr
      subst hr; subst hg
      have h : word (nm 0 d) = E.str s (gradeOf E.N 1) := w
      rwa [gradeOf_one] at h
  | e :: rest, g, d, hg, w, r, hr => by
      simp only [tailDrops,List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact w.2.1
      · refine tailWords_drops s rest (predGrade E.N g) e ?_ w.2.2.2.2.2 r hr
        rw [hg,predGrade_gradeOf _ _ E.N_pos (by simp)]
        simp

namespace SeedPlan

variable {T E nm S word}

/-- A host output ribbon carries the host word. -/
theorem Good.hostWord (good : S.Good T E nm word) {r : ℕ} (hr : r ∈ S.hostsOut nm) : word r = [(T.L.host,false)] := by
  obtain ⟨v,hv,h | ⟨d,hd,h⟩⟩ := S.mem_hostsOut nm hr
  · rw [h]; exact (good.wHost v hv).1
  · rw [h]; exact (good.wHost v hv).2 d (List.mem_cons_of_mem _ hd)

end SeedPlan


/-- A list built vertex by vertex from ribbons named by the darts of each vertex, distinct within a
vertex, has distinct entries. -/
theorem flatMap_named_nodup (inj : NamesInj nm) (f : SeedVertex → List ℕ)
    (named : ∀ v r, r ∈ f v → ∃ t < 9, ∃ d ∈ v.darts, r = nm t d) (each : ∀ v, v ∈ S.verts → (f v).Nodup) :
    ∀ l : List SeedVertex, (∀ v ∈ l, v ∈ S.verts) → (l.flatMap SeedVertex.darts).Nodup → (l.flatMap f).Nodup
  | [], _, _ => List.nodup_nil
  | v :: l, sub, nd => by
      rw [List.flatMap_cons] at nd ⊢
      have disj := (List.nodup_append.mp nd).2.2
      refine List.nodup_append.mpr ⟨each v (sub v List.mem_cons_self),
        flatMap_named_nodup inj f named each l (fun w h => sub w (List.mem_cons_of_mem v h))
            (List.nodup_append.mp nd).2.1,
        fun r hr r' hr' e => ?_⟩
      subst e
      obtain ⟨w,hw,hrw⟩ := List.mem_flatMap.mp hr'
      obtain ⟨t,ht,d,hd,h⟩ := named v r hr
      obtain ⟨t',ht',d',hd',h'⟩ := named w r hrw
      rw [h] at h'
      have := (inj t d t' d' ht ht' h').2
      subst this
      exact disj d hd d (List.mem_flatMap.mpr ⟨w,hw,hd'⟩) rfl

/-- The drops of a tail with distinct darts are distinct. -/
theorem tailDrops_nodup (inj : NamesInj nm) : ∀ (d : ℕ) (ds : List ℕ), (d :: ds).Nodup → (tailDrops nm d ds).Nodup
  | _, [], _ => List.nodup_singleton _
  | d, e :: rest, nd => by
      simp only [tailDrops]
      refine List.nodup_cons.mpr ⟨fun h => ?_,tailDrops_nodup inj e rest (List.nodup_cons.mp nd).2⟩
      obtain ⟨d',hd',h' | h'⟩ := mem_tailDrops' nm e rest _ h
      · exact absurd (inj 1 d 0 d' (by omega) (by omega) h').1 (by omega)
      · exact (List.nodup_cons.mp nd).1 ((inj 1 d 1 d' (by omega) (by omega) h').2 ▸ hd')

/-- The shared ribbons of the seed plan are distinct. -/
theorem SeedPlan.shared_nodup (inj : NamesInj nm) (nd : (S.verts.flatMap SeedVertex.darts).Nodup) :
    (S.shared nm).Nodup := by
  have vnd : ∀ v ∈ S.verts, v.darts.Nodup := fun v hv => (List.nodup_flatMap.mp nd).1 v hv
  have legsNd : (S.legs nm).Nodup := by
    refine flatMap_named_nodup nm S inj (fun v => v.rest.map (nm 4)) (fun v r hr => ?_) (fun v hv => ?_) S.verts
      (fun _ h => h) nd
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
      exact ⟨4,by omega,d,List.mem_cons_of_mem _ hd,rfl⟩
    · exact ((List.nodup_cons.mp (vnd v hv)).2).map_on fun a _ b _ h => (inj 4 a 4 b (by omega) (by omega) h).2
  have hostsNd : (S.hostsOut nm).Nodup := by
    refine flatMap_named_nodup nm S inj (fun v => nm 7 v.first :: v.rest.map (nm 8)) (fun v r hr => ?_) (fun v hv => ?_)
      S.verts (fun _ h => h) nd
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨7,by omega,v.first,List.mem_cons_self,rfl⟩
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
        exact ⟨8,by omega,d,List.mem_cons_of_mem _ hd,rfl⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_,((List.nodup_cons.mp (vnd v hv)).2).map_on
        fun a _ b _ h => (inj 8 a 8 b (by omega) (by omega) h).2⟩
      obtain ⟨d,_,h⟩ := List.mem_map.mp h
      exact absurd (inj 8 d 7 v.first (by omega) (by omega) h).1 (by omega)
  have dropsNd : (S.drops nm).Nodup := by
    refine flatMap_named_nodup nm S inj (fun v => tailDrops nm v.first v.rest) (fun v r hr => ?_)
      (fun v hv => tailDrops_nodup nm inj v.first v.rest (vnd v hv)) S.verts (fun _ h => h) nd
    obtain ⟨d,hd,h | h⟩ := mem_tailDrops' nm v.first v.rest r hr
    · exact ⟨0,by omega,d,hd,h⟩
    · exact ⟨1,by omega,d,hd,h⟩
  unfold SeedPlan.shared
  refine List.nodup_append.mpr ⟨legsNd,List.nodup_append.mpr ⟨hostsNd,dropsNd,fun r hr r' hr' e => ?_⟩,
    fun r hr r' hr' e => ?_⟩
  · subst e
    obtain ⟨v,_,h | ⟨d,_,h⟩⟩ := S.mem_hostsOut nm hr
    · obtain ⟨w,_,hw⟩ := S.mem_drops nm hr'
      obtain ⟨d',_,h' | h'⟩ := mem_tailDrops' nm w.first w.rest _ hw <;> rw [h] at h' <;>
        exact absurd (inj _ _ _ _ (by omega) (by omega) h').1 (by omega)
    · obtain ⟨w,_,hw⟩ := S.mem_drops nm hr'
      obtain ⟨d',_,h' | h'⟩ := mem_tailDrops' nm w.first w.rest _ hw <;> rw [h] at h' <;>
        exact absurd (inj _ _ _ _ (by omega) (by omega) h').1 (by omega)
  · subst e
    obtain ⟨v,_,d,_,h⟩ := S.mem_legs nm hr
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨w,_,h' | ⟨d',_,h'⟩⟩ := S.mem_hostsOut nm hr' <;> rw [h] at h' <;>
        exact absurd (inj _ _ _ _ (by omega) (by omega) h').1 (by omega)
    · obtain ⟨w,_,hw⟩ := S.mem_drops nm hr'
      obtain ⟨d',_,h' | h'⟩ := mem_tailDrops' nm w.first w.rest _ hw <;> rw [h] at h' <;>
        exact absurd (inj _ _ _ _ (by omega) (by omega) h').1 (by omega)

/-- **One colour per vertex** (Lemma 14.3: each `X_v` contributes one sum over a colour): the
contraction of the seed drawing is the sum, over one colour `σ i` for every vertex, of the
contraction over the shared ribbons of the other corners, the edge coupons and the vertex terms. -/
theorem SeedPlan.value_sigma (good : S.Good T E nm word) (more : WordProgram) (hws : ws = E.fixedWords ++ more)
    (c0 : ℕ → List ℕ) :
    sumCol T.alphabet.dim word (S.ribbons nm) (nodeProd T ws word (S.nodes T E nm)) c0 =
      ∑ σ : Fin S.verts.length → Fin T.q, sumCol T.alphabet.dim word (S.shared nm)
        (fun c => nodeProd T ws word (S.others T nm ++ S.edgeNodes T E nm) c *
          ∏ i, S.gadgetTerm T E nm S.verts[i] (σ i).val c) c0 := by
  rw [S.value_gadgets T E nm ws word good.inj good.darts good.hinShared good.edgesDrops c0,← sumCol_finset_sum]
  refine sumCol_congr _ _ _ (S.shared_nodup nm good.inj good.darts) _ _ _ fun c valid _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun i (x : Fin T.q) => S.gadgetTerm T E nm S.verts[i] x.val c),
    show (∏ i : Fin S.verts.length, ∑ x : Fin T.q, S.gadgetTerm T E nm S.verts[i] x.val c) =
      (S.verts.map fun v => ∑ x : Fin T.q, S.gadgetTerm T E nm v x.val c).prod from
      Fin.prod_univ_fun_getElem S.verts (fun v => ∑ x : Fin T.q, S.gadgetTerm T E nm v x.val c)]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  have vnd : v.darts.Nodup := (List.nodup_flatMap.mp good.darts).1 v hv
  have inShared : ∀ r, r ∈ S.hostsOut nm → r ∈ S.shared nm := fun r h => by simp [SeedPlan.shared,h]
  obtain ⟨a,ha,_⟩ := valid_single T.alphabet.dim
    ((good.hostWord ((good.hinShared v hv).1)) ▸ valid _ (inShared _ (good.hinShared v hv).1))
  have h7 : nm 7 v.first ∈ S.hostsOut nm := List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_self⟩
  obtain ⟨b,hb,_⟩ := valid_single T.alphabet.dim ((good.hostWord h7) ▸ valid _ (inShared _ h7))
  have hinOut : S.hin v.first ∉ gadgetInternal nm v.first v.rest := fun h =>
    S.shared_not_internal nm good.inj good.darts (inShared _ (good.hinShared v hv).1) (List.mem_flatMap.mpr ⟨v,hv,h⟩)
  rw [gadget_value T E ws word nm good.qne good.inj v.shore v.state v.first v.rest (S.hin v.first) (good.states v hv)
    (good.grades v hv) vnd
    hinOut more hws (good.wLeg v hv v.first List.mem_cons_self) ((good.wHost v hv).2 v.first List.mem_cons_self)
    (good.wDecLeg v hv) (good.wDecIn v hv) (good.wTail v hv) a b c ha hb
    (fun e he => by
      rw [← good.wLeg v hv e (List.mem_cons_of_mem _ he)]
      exact valid _ (by simp only [SeedPlan.shared,List.mem_append]; exact Or.inl (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem he⟩)))
    (fun r hr => by
      rw [← tailWords_drops T E nm word v.shore v.rest _ v.first rfl (good.wTail v hv) r hr]
      exact valid _
          (by simp only [SeedPlan.shared, List.mem_append]; exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨v, hv, hr⟩))))]
  simp only [SeedPlan.gadgetTerm,ha,hb,List.headD_cons]

end SymPlGH.Record.Direct
