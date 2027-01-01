module

public import SymPlGH.Even.Direct.Seed.SeedGlobal

/-!
# The seed drawing: contraction of the vertex gadgets

Lemma 14.3 (each `X_v` contributes one sum over a
colour) and Lemma 14.34. The ribbons of a seed are the shared ribbons
(legs of the other corners, host ribbons, dropped letters) and the ribbons inside the vertex
gadgets; a gadget reads only its own inside ribbons and shared ribbons, so the contraction over
the inside ribbons is the product of the gadget values (`seed_value_gadgets`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ) (S : SeedPlan)

/-- A dart lies in the darts of one vertex only. -/
theorem owner_unique_list : ∀ (l : List SeedVertex), (l.flatMap SeedVertex.darts).Nodup → ∀ {v v' : SeedVertex},
    v ∈ l → v' ∈ l → ∀ {d : ℕ}, d ∈ v.darts → d ∈ v'.darts → v = v'
  | [], _, _, _, hv, _, _, _, _ => absurd hv List.not_mem_nil
  | w :: ws, nd, v, v', hv, hv', d, hd, hd' => by
      rw [List.flatMap_cons] at nd
      have disj := (List.nodup_append.mp nd).2.2
      rcases List.mem_cons.mp hv with e1 | t1
      · rcases List.mem_cons.mp hv' with e2 | t2
        · rw [e1,e2]
        · subst e1
          exact absurd (List.mem_flatMap.mpr ⟨v',t2,hd'⟩ : d ∈ ws.flatMap SeedVertex.darts) fun h => disj d hd d h rfl
      · rcases List.mem_cons.mp hv' with e2 | t2
        · subst e2
          exact absurd (List.mem_flatMap.mpr ⟨v,t1,hd⟩ : d ∈ ws.flatMap SeedVertex.darts) fun h => disj d hd' d h rfl
        · exact owner_unique_list ws (List.nodup_append.mp nd).2.1 t1 t2 hd hd'

/-- A dart lies in the darts of one vertex only. -/
theorem SeedPlan.owner_unique (nd : (S.verts.flatMap SeedVertex.darts).Nodup) {v v' : SeedVertex} (hv : v ∈ S.verts)
    (hv' : v' ∈ S.verts) {d : ℕ} (hd : d ∈ v.darts) (hd' : d ∈ v'.darts) : v = v' :=
  owner_unique_list S.verts nd hv hv' hd hd'

/-- A leg ribbon is named from a later dart of a vertex. -/
theorem SeedPlan.mem_legs {r : ℕ} (h : r ∈ S.legs nm) : ∃ v ∈ S.verts, ∃ d ∈ v.rest, r = nm 4 d := by
  simp only [SeedPlan.legs,List.mem_flatMap,List.mem_map] at h
  obtain ⟨v,hv,d,hd,rfl⟩ := h
  exact ⟨v,hv,d,hd,rfl⟩

/-- A host output ribbon is named from the first dart or a later dart of a vertex. -/
theorem SeedPlan.mem_hostsOut {r : ℕ} (h : r ∈ S.hostsOut nm) :
    ∃ v ∈ S.verts, r = nm 7 v.first ∨ ∃ d ∈ v.rest, r = nm 8 d := by
  simp only [SeedPlan.hostsOut,List.mem_flatMap,List.mem_cons,List.mem_map] at h
  obtain ⟨v,hv,h | ⟨d,hd,rfl⟩⟩ := h
  · exact ⟨v,hv,Or.inl h⟩
  · exact ⟨v,hv,Or.inr ⟨d,hd,rfl⟩⟩

/-- A tail drop is named from a dart of the tail. -/
theorem mem_tailDrops' : ∀ (d : ℕ) (es : List ℕ), ∀ r ∈ tailDrops nm d es, ∃ d' ∈ d :: es, r = nm 0 d' ∨ r = nm 1 d'
  | d, [], r, hr => by simp [tailDrops] at hr; exact ⟨d,List.mem_cons_self,Or.inl hr⟩
  | d, e :: es, r, hr => by
      simp only [tailDrops,List.mem_cons] at hr
      rcases hr with hr | hr
      · exact ⟨d,List.mem_cons_self,Or.inr hr⟩
      · obtain ⟨d',hd',h⟩ := mem_tailDrops' e es r hr
        exact ⟨d',List.mem_cons_of_mem d hd',h⟩

/-- A drop ribbon is a tail drop of some vertex. -/
theorem SeedPlan.mem_drops {r : ℕ} (h : r ∈ S.drops nm) : ∃ v ∈ S.verts, r ∈ tailDrops nm v.first v.rest := by
  simp only [SeedPlan.drops,List.mem_flatMap] at h
  exact h

/-- An internal ribbon is a gadget internal ribbon of some vertex. -/
theorem SeedPlan.mem_internals {r : ℕ} (h : r ∈ S.internals nm) : ∃ v ∈ S.verts, r ∈ gadgetInternal nm v.first v.rest := by
  simp only [SeedPlan.internals,List.mem_flatMap] at h
  exact h

/-- **The shared ribbons are not inside any gadget.** -/
theorem SeedPlan.shared_not_internal (inj : NamesInj nm) (nd : (S.verts.flatMap SeedVertex.darts).Nodup)
    {r : ℕ} (hs : r ∈ S.shared nm) (hi : r ∈ S.internals nm) : False := by
  obtain ⟨v,hv,hiv⟩ := S.mem_internals nm hi
  obtain ⟨t,ht,d,hd,rfl,t1,t7,first,zero⟩ := mem_gadgetInternal nm v.first v.rest _ hiv
  have vnd : v.darts.Nodup := (List.nodup_flatMap.mp nd).1 v hv
  have firstOut : v.first ∉ v.rest := (List.nodup_cons.mp vnd).1
  simp only [SeedPlan.shared,List.mem_append] at hs
  rcases hs with hs | hs | hs
  · obtain ⟨v',hv',d',hd',h⟩ := S.mem_legs nm hs
    obtain ⟨et,ed⟩ := inj t d 4 d' ht (by omega) h
    subst et; subst ed
    have := S.owner_unique nd hv hv' hd (List.mem_cons_of_mem _ hd')
    subst this
    exact firstOut (first (Or.inl rfl) ▸ hd')
  · obtain ⟨v',hv',h | ⟨d',hd',h⟩⟩ := S.mem_hostsOut nm hs
    · exact t7 (inj t d 7 v'.first ht (by omega) h).1
    · obtain ⟨et,ed⟩ := inj t d 8 d' ht (by omega) h
      subst et; subst ed
      have := S.owner_unique nd hv hv' hd (List.mem_cons_of_mem _ hd')
      subst this
      exact firstOut (first (Or.inr (Or.inr (Or.inr rfl))) ▸ hd')
  · obtain ⟨v',hv',hdv'⟩ := S.mem_drops nm hs
    obtain ⟨d',hd',h | h⟩ := mem_tailDrops' nm v'.first v'.rest _ hdv'
    · obtain ⟨et,ed⟩ := inj t d 0 d' ht (by omega) h
      subst et; subst ed
      have := S.owner_unique nd hv hv' hd hd'
      subst this
      exact tailInternal_drops_apart nm inj v.first v.rest vnd _ (zero rfl) hdv'
    · exact t1 (inj t d 1 d' ht (by omega) h).1

/-- The ribbons inside one gadget are distinct. -/
theorem gadgetInternal_nodup (inj : NamesInj nm) (i0 : ℕ) (ds : List ℕ) (nd : (i0 :: ds).Nodup) :
    (gadgetInternal nm i0 ds).Nodup := by
  have i0Out : i0 ∉ ds := (List.nodup_cons.mp nd).1
  have dsNd : ds.Nodup := (List.nodup_cons.mp nd).2
  have tnd := tailInternal_nodup nm inj i0 ds nd
  have tagIn : ∀ r ∈ tailInternal nm i0 ds, ∃ t, (t = 0 ∨ t = 2) ∧ ∃ d ∈ i0 :: ds, r = nm t d ∧ (t = 2 → d ∈ ds) := by
    intro r hr
    rcases mem_tailInternal nm i0 ds r hr with ⟨h,_⟩ | ⟨e,he,h | ⟨h,_⟩⟩
    · exact ⟨0,Or.inl rfl,i0,List.mem_cons_self,h,by omega⟩
    · exact ⟨2,Or.inr rfl,e,List.mem_cons_of_mem i0 he,h,fun _ => he⟩
    · exact ⟨0,Or.inl rfl,e,List.mem_cons_of_mem i0 he,h,by omega⟩
  have notTail : ∀ t d, t < 9 → t ≠ 0 → t ≠ 2 → nm t d ∉ tailInternal nm i0 ds := by
    intro t d ht h0 h2 hr
    obtain ⟨t',ht',d',_,h,_⟩ := tagIn _ hr
    have := (inj t d t' d' ht (by omega) h).1
    omega
  have rootsNd : (ds.map (nm 3)).Nodup := dsNd.map_on fun e _ e' _ h => (inj 3 e 3 e' (by omega) (by omega) h).2
  unfold gadgetInternal
  refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨rootsNd,?_,?_⟩⟩
  · simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨fun ⟨e,_,h⟩ => absurd (inj 3 e 4 i0 (by omega) (by omega) h).1 (by omega),
      fun h => absurd (inj 4 i0 8 i0 (by omega) (by omega) h).1 (by omega),
      fun h => absurd (inj 4 i0 5 i0 (by omega) (by omega) h).1 (by omega),
      notTail 4 i0 (by omega) (by omega) (by omega),
      fun h => absurd (inj 4 i0 6 i0 (by omega) (by omega) h).1 (by omega)⟩
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨tnd,List.nodup_singleton _,?_⟩⟩⟩
    · simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,not_or]
      exact ⟨fun h => absurd (inj 8 i0 5 i0 (by omega) (by omega) h).1 (by omega),notTail 8 i0 (by omega) (by omega) (by omega),
        fun h => absurd (inj 8 i0 6 i0 (by omega) (by omega) h).1 (by omega)⟩
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨notTail 5 i0 (by omega) (by omega) (by omega),fun h => absurd (inj 5 i0 6 i0 (by omega) (by omega) h).1 (by omega)⟩
    · intro r hr r' hr' e
      rw [List.mem_singleton.mp hr'] at e
      exact notTail 6 i0 (by omega) (by omega) (by omega) (e ▸ hr)
  · intro r hr r' hr' e
    subst e
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hr'
    rcases hr' with h | h | h | h
    · exact absurd (inj 3 d 8 i0 (by omega) (by omega) h).1 (by omega)
    · exact absurd (inj 3 d 5 i0 (by omega) (by omega) h).1 (by omega)
    · exact notTail 3 d (by omega) (by omega) (by omega) h
    · exact absurd (inj 3 d 6 i0 (by omega) (by omega) h).1 (by omega)

variable (ws : WordProgram) (word : ℕ → Word)

/-- The block of a vertex gadget: its inside ribbons and its node product. -/
def SeedPlan.gadgetBlock (v : SeedVertex) : List ℕ × ((ℕ → List ℕ) → K') :=
  (gadgetInternal nm v.first v.rest, nodeProd T ws word (gadgetNodes T E nm v.shore v.state v.first v.rest (S.hin v.first)))

/-- A ribbon inside the gadget of a vertex is named by one of its darts. -/
theorem gadgetInternal_named {i0 : ℕ} {ds : List ℕ} {r : ℕ} (h : r ∈ gadgetInternal nm i0 ds) :
    ∃ t < 9, ∃ d ∈ i0 :: ds, r = nm t d := by
  obtain ⟨t,ht,d,hd,e,_⟩ := mem_gadgetInternal nm i0 ds r h
  exact ⟨t,ht,d,hd,e⟩

/-- The ribbons of distinct vertices are apart, when the first host inputs are shared. -/
theorem SeedPlan.blocks_apart (inj : NamesInj nm) (nd : (S.verts.flatMap SeedVertex.darts).Nodup)
    (hinShared : ∀ v ∈ S.verts, S.hin v.first ∈ S.hostsOut nm) :
    ∀ l : List SeedVertex, (∀ v ∈ l, v ∈ S.verts) → (l.flatMap SeedVertex.darts).Nodup →
      BlocksApart (l.map (S.gadgetBlock T E nm ws word))
  | [], _, _ => trivial
  | v :: l, sub, ndl => by
      rw [List.flatMap_cons] at ndl
      have disj := (List.nodup_append.mp ndl).2.2
      have hv := sub v List.mem_cons_self
      have subl : ∀ v' ∈ l, v' ∈ S.verts := fun v' h => sub v' (List.mem_cons_of_mem v h)
      -- a port of a gadget inside another gadget of the list is impossible
      have apart : ∀ (a b : SeedVertex), a ∈ S.verts → b ∈ S.verts → (∀ d ∈ a.darts, d ∉ b.darts) →
          ∀ r ∈ gadgetInternal nm b.first b.rest,
            r ∉ nodePorts (gadgetNodes T E nm a.shore a.state a.first a.rest (S.hin a.first)) := by
        intro a b ha hb ab r hr hp
        rcases mem_gadgetPorts T E nm a.shore a.state a.first a.rest _ r hp with h | ⟨t,ht,d,hd,h⟩
        · subst h
          exact S.shared_not_internal nm inj nd (by simp [SeedPlan.shared,hinShared a ha])
            (List.mem_flatMap.mpr ⟨b,hb,hr⟩)
        · obtain ⟨t',ht',d',hd',h'⟩ := gadgetInternal_named nm hr
          rw [h'] at h
          have := (inj t' d' t d ht' ht h).2
          subst this
          exact ab d' hd hd'
      refine ⟨?_,?_,SeedPlan.blocks_apart inj nd hinShared l subl (List.nodup_append.mp ndl).2.1⟩
      · simp only [SeedPlan.gadgetBlock,List.flatMap_map]
        refine indep_nodes T.alphabet ws word _ _ fun r hr hp => ?_
        obtain ⟨b,hb,hrb⟩ := List.mem_flatMap.mp hr
        exact apart v b hv (subl b hb) (fun d hd hd' => disj d hd d (List.mem_flatMap.mpr ⟨b,hb,hd'⟩) rfl) r hrb hp
      · intro b' hb'
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hb'
        refine indep_nodes T.alphabet ws word _ _ fun r hr hp => ?_
        exact apart b v (subl b hb) hv (fun d hd hd' => disj d hd' d (List.mem_flatMap.mpr ⟨b,hb,hd⟩) rfl) r hr hp

omit [StarRing K'] in
/-- The product over a flat map is the product of the products. -/
theorem prod_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → K') :
    ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]

/-- The internal ribbons of the seed plan are distinct. -/
theorem SeedPlan.internals_nodup (inj : NamesInj nm) (nd : (S.verts.flatMap SeedVertex.darts).Nodup) :
    (S.internals nm).Nodup := by
  have aux : ∀ l : List SeedVertex, (l.flatMap SeedVertex.darts).Nodup →
      (l.flatMap fun v => gadgetInternal nm v.first v.rest).Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons v l ih =>
        intro ndl
        rw [List.flatMap_cons] at ndl ⊢
        have disj := (List.nodup_append.mp ndl).2.2
        refine List.nodup_append.mpr ⟨gadgetInternal_nodup nm inj v.first v.rest (List.nodup_append.mp ndl).1,
          ih (List.nodup_append.mp ndl).2.1,fun r hr r' hr' e => ?_⟩
        subst e
        obtain ⟨b,hb,hrb⟩ := List.mem_flatMap.mp hr'
        obtain ⟨t,ht,d,hd,h⟩ := gadgetInternal_named nm hr
        obtain ⟨t',ht',d',hd',h'⟩ := gadgetInternal_named nm hrb
        rw [h] at h'
        have := (inj t d t' d' ht ht' h').2
        subst this
        exact disj d hd d (List.mem_flatMap.mpr ⟨b,hb,hd'⟩) rfl
  exact aux S.verts nd

/-- **The gadgets contract separately** (Lemma 14.3: each `X_v` contributes one sum over a colour;
Lemma 14.34): the contraction of the seed over all its ribbons is the contraction over the shared
ribbons of the other corners, the edge coupons and the product of the gadget values. -/
theorem SeedPlan.value_gadgets (inj : NamesInj nm) (nd : (S.verts.flatMap SeedVertex.darts).Nodup)
    (hinShared : ∀ v ∈ S.verts, S.hin v.first ∈ S.hostsOut nm ∧ ∀ d ∈ v.rest, S.hin d ∈ S.hostsOut nm)
    (edgesDrops : ∀ e ∈ S.edges, S.dropOf nm e.1 ∈ S.drops nm ∧ S.dropOf nm e.2 ∈ S.drops nm) (c0 : ℕ → List ℕ) :
    sumCol T.alphabet.dim word (S.ribbons nm) (nodeProd T ws word (S.nodes T E nm)) c0 =
      sumCol T.alphabet.dim word (S.shared nm) (fun c => nodeProd T ws word (S.others T nm ++ S.edgeNodes T E nm) c *
        (S.verts.map fun v => sumCol T.alphabet.dim word (gadgetInternal nm v.first v.rest)
          (nodeProd T ws word (gadgetNodes T E nm v.shore v.state v.first v.rest (S.hin v.first))) c).prod) c0 := by
  unfold SeedPlan.ribbons
  rw [sumCol_append]
  congr 1
  funext c
  have split : nodeProd T ws word (S.nodes T E nm) = fun c' => nodeProd T ws word (S.others T nm ++ S.edgeNodes T E nm) c' *
      nodeProd T ws word (S.gadgets T E nm) c' := by
    funext c'
    simp only [nodeProd,SeedPlan.nodes,List.map_append,List.prod_append]
    ring
  rw [split]
  -- the other corners and the edge coupons read shared ribbons only
  have restIndep : Indep (nodeProd T ws word (S.others T nm ++ S.edgeNodes T E nm)) (S.internals nm) := by
    refine indep_nodes T.alphabet ws word _ _ fun r hr hp => S.shared_not_internal nm inj nd ?_ hr
    simp only [nodePorts,List.mem_flatMap,List.mem_append] at hp
    obtain ⟨node,hnode,hport⟩ := hp
    simp only [SeedPlan.shared,List.mem_append]
    rcases hnode with hnode | hnode
    · simp only [SeedPlan.others,List.mem_flatMap,List.mem_map] at hnode
      obtain ⟨v,hv,d,hd,rfl⟩ := hnode
      simp only [SeedPlan.otherCorner,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
        or_false] at hport
      rcases hport with rfl | rfl | rfl
      · exact Or.inl (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hd⟩)
      · exact Or.inr (Or.inl ((hinShared v hv).2 d hd))
      · exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_of_mem _ (List.mem_map_of_mem hd)⟩))
    · simp only [SeedPlan.edgeNodes,List.mem_map] at hnode
      obtain ⟨e,he,rfl⟩ := hnode
      simp only [SeedPlan.edgeNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hport
      rcases hport with rfl | rfl
      · exact Or.inr (Or.inr (edgesDrops e he).1)
      · exact Or.inr (Or.inr (edgesDrops e he).2)
  rw [sumCol_mul_left T.alphabet.dim word _ _ _ restIndep c]
  congr 1
  have blocks := sumCol_prod_blocks T.alphabet.dim word (S.verts.map (S.gadgetBlock T E nm ws word))
    (by simpa [List.flatMap_map,SeedPlan.gadgetBlock,SeedPlan.internals] using S.internals_nodup nm inj nd)
    (S.blocks_apart T E nm ws word inj nd (fun v hv => (hinShared v hv).1) S.verts (fun _ h => h) nd) c
  simp only [List.flatMap_map,List.map_map,Function.comp_def,SeedPlan.gadgetBlock] at blocks
  rw [show S.internals nm = S.verts.flatMap (fun v => gadgetInternal nm v.first v.rest) from rfl]
  rw [← blocks]
  congr 1
  funext c'
  simp only [nodeProd,SeedPlan.gadgets,prod_map_flatMap]

end SymPlGH.Record.Direct
