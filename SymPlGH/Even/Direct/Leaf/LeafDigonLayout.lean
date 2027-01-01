module

public import SymPlGH.Even.Direct.Leaf.LeafPetalSeparation

/-!
# The darts of a black leaf petal whose hub has degree two, in a written state

See Lemmas 14.9 and 14.11. At a black leaf petal `{d, e = face d}` whose hub has degree two as
well (`rot (rot e) = e`), the two endpoints are the leaf `v` of `d` and the hub of `e`: `d` and `e` are distinct black
darts at distinct vertices of opposite shores, each the only black dart at its vertex, and the COPY node of each
endpoint has the one leg of its corner (`blackDigon_darts`). The drawing holds the two COPY nodes, the two corners, the
stems and fringe leaves of `d` and `e`, and the rest (`blackDigon_layout`); the leg and host ribbons the writer reads
are
distinct and apart from the old ribbons (`blackDigon_separation`), and the pass of the corner of `d` over its fringe
leaves has its separation hypotheses (`digon_pass_sep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

variable {M : LiveMap}

/-- **The black darts at a vertex of degree two**: when `rot (rot x) = x` for a black dart `x`, the black darts at its
vertex are `[x]`. -/
theorem blackDarts_vertex_two (col : M.Coloured) {x : ℕ} (hx : x < M.count) (xb : M.black x = true)
    (rr : M.rot (M.rot x) = x) : (M.blackDarts.filter fun i => M.vertex i = M.vertex x) = [x] := by
  set l := M.blackDarts.filter fun i => M.vertex i = M.vertex x with hl
  have nd : l.Nodup := M.blackDarts_nodup.filter _
  have rb : M.black (M.rot x) = false := by rw [col.black_rot x hx,xb]; rfl
  have cyc : ∀ k, M.rot^[k] x = x ∨ M.rot^[k] x = M.rot x := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
        rcases ih with h | h
        · right; rw [Function.iterate_succ_apply',h]
        · left; rw [Function.iterate_succ_apply',h,rr]
  have all : ∀ i ∈ l, i = x := by
    intro i hi
    simp only [hl,List.mem_filter,decide_eq_true_eq] at hi
    obtain ⟨hiB,hv⟩ := hi
    obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hiB
    obtain ⟨n,hn⟩ := col.reach_of_vertex x i hx ilt hv.symm
    rcases cyc n with h | h
    · rw [← hn,h]
    · rw [← hn,h,rb] at ib; exact absurd ib (by simp)
  have xIn : x ∈ l := by simp [hl,(M.mem_blackDarts x).mpr ⟨hx,xb⟩]
  obtain ⟨l₁,l₂,hsplit⟩ := List.append_of_mem xIn
  have h₁ : l₁ = [] := by
    rcases l₁ with _ | ⟨y,ys⟩
    · rfl
    · exfalso
      have hy : y = x := all y (by rw [hsplit]; simp)
      have := nd
      rw [hsplit,hy] at this
      simp at this
  have h₂ : l₂ = [] := by
    rcases l₂ with _ | ⟨y,ys⟩
    · rfl
    · exfalso
      have hy : y = x := all y (by rw [hsplit]; simp)
      have := nd
      rw [hsplit,h₁,hy] at this
      simp at this
  rw [hsplit,h₁,h₂]; rfl

/-- **The darts of a black leaf petal whose hub has degree two** (Lemmas 14.9 and 14.11): `d` and `e = face d` are
distinct black darts at distinct vertices of opposite shores, `face e = d`, each is the only black dart at its vertex,
and the COPY node of each endpoint has the one leg of its corner. -/
theorem blackDigon_darts {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (rr : M.rot (M.rot (M.face d)) = M.face d) :
    let e := M.face d
    [d,e].Nodup ∧ (∀ i ∈ [d,e], i ∈ M.blackDarts) ∧ M.vertex d ≠ M.vertex e ∧ M.face e = d ∧
      M.shore e = !M.shore d ∧ M.vertex d ∈ M.vertexReps ∧ M.vertex e ∈ M.vertexReps ∧
      (M.blackDarts.filter fun i => M.vertex i = M.vertex d) = [d] ∧
      (M.blackDarts.filter fun i => M.vertex i = M.vertex e) = [e] ∧
      legs (M.vertex d) = [root d] ∧ legs (M.vertex e) = [root e] := by
  intro e
  have col := W.coloured
  have sh := W.shored
  obtain ⟨ee,elt,eb,fe,ed,rlt,rb,ve,vr⟩ := b.facts col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dB := memB d b.lt b.black
  have eB := memB e elt eb
  have se : M.shore e = !M.shore d := by
    show M.shore (M.face d) = !M.shore d
    rw [ee,(sh _ rlt).2,(sh d b.lt).1]
  refine ⟨?_,?_,Ne.symm ve,fe,se,col.vertex_mem_reps _ b.lt,col.vertex_mem_reps _ elt,
    blackDarts_vertex_two col b.lt b.black b.rotRot,blackDarts_vertex_two col elt eb rr,
    legs_degreeTwo M legs root col W.copyLegs d dB b.rotRot,legs_degreeTwo M legs root col W.copyLegs e eB rr⟩
  · exact List.nodup_cons.mpr ⟨fun h => ed (List.mem_singleton.mp h).symm,List.nodup_singleton _⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact dB
    · exact eB

/-- **The node layout at two black darts** (Section 14): the corners, stems and fringe leaves of two
distinct black darts
`d`, `e` first, then the other corners, the COPY nodes, the other stems and fringe leaves, and the old nodes. -/
theorem two_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap)
    (nodes : List MacroVertex) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : nodes.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      physical ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (d e : ℕ) (darts : [d,e].Nodup) (inB : ∀ i ∈ [d,e], i ∈ M.blackDarts) :
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    nodes.Perm (M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
      (S d ++ S e ++ F d ++ F e ++
        (M.blackDarts.filter fun i => decide (i ∉ [d,e])).map (M.cornerOf T.L hostIn) ++
        M.copies T.L legs ++
        (M.blackDarts.filter fun i => decide (i ∉ [d,e])).flatMap (fun i => S i ++ F i) ++
        old)) := by
  intro S F
  have bSplit := perm_split M.blackDarts [d,e] M.blackDarts_nodup darts inB
  have corners : (M.corners T.L hostIn).Perm
      ([d,e].map (M.cornerOf T.L hostIn) ++
        (M.blackDarts.filter fun i => decide (i ∉ [d,e])).map (M.cornerOf T.L hostIn)) := by
    rw [← List.map_append]; exact bSplit.map _
  have phys : physical.Perm ([d,e].flatMap (fun i => S i ++ F i) ++
      (M.blackDarts.filter fun i => decide (i ∉ [d,e])).flatMap (fun i => S i ++ F i)) := by
    rw [← List.flatMap_append]; exact hPhys.trans (bSplit.flatMap_right _)
  refine hn.trans ?_
  have big := ((corners.append (List.Perm.refl (M.copies T.L legs))).append
    (List.Perm.refl ([] : List MacroVertex))).append phys |>.append (List.Perm.refl old)
  simp only [List.map_nil,List.append_nil] at big ⊢
  refine big.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,
    List.count_cons,List.count_nil]
  omega

/-- The nodes of a written state outside the region of a black leaf petal whose hub has degree two. -/
def blackDigonRest {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : List MacroVertex :=
  let ds := [d,M.face d]
  (M.blackDarts.filter fun i => decide (i ∉ ds)).map (M.cornerOf T.L hostIn) ++
    (M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])).map (fun v => copyNode T.L (legs v)) ++
    (M.blackDarts.filter fun i => decide (i ∉ ds)).flatMap (fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
    old

/-- **The node layout at a black leaf petal whose hub has degree two** (Section 14): the two COPY nodes on the one
leg of each corner, the two corners, their stems and fringe leaves, and the rest. -/
theorem blackDigon_layout {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (rr : M.rot (M.rot (M.face d)) = M.face d) :
    let e := M.face d
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    m.2.2.Perm (copyNode T.L [root d] :: copyNode T.L [root e] ::
      M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
      (S d ++ S e ++ F d ++ F e ++ blackDigonRest T M hostIn legs old root stem fringe d)) := by
  unfold blackDigonRest
  dsimp only
  obtain ⟨nd2,inB,vde,-,-,vx,vy,-,-,lx,ly⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d b rr
  set e := M.face d with he
  have L := two_nodes T M m.2.2 hostIn legs physical old root stem fringe W.nodes W.phys d e nd2 inB
  dsimp only at L
  have vs := perm_split M.vertexReps [M.vertex d,M.vertex e] M.vertexReps_nodup (by
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,not_false_eq_true]
    exact vde) (by
    intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> assumption)
  have copies := vs.map (fun v => copyNode T.L (legs v))
  refine L.trans ?_
  unfold LiveMap.copies
  rw [List.perm_iff_count]; intro v
  have cc := copies.count_eq v
  simp only [List.map_append,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.append_nil,lx,ly] at cc ⊢
  omega

/-- **The separation of the ribbons of a black leaf petal whose hub has degree two** (Section 14): the leg and host
ribbons read by the writer are distinct (`master`), the `Y` ribbons of the two stems and the old ribbons of the fringe
leaves of the face lie outside them, each stem has distinct `Y` ribbons, the old ribbons of the fringe leaves are
distinct and differ from the `Y` ribbons of the stems. -/
theorem blackDigon_separation {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (rr : M.rot (M.rot (M.face d)) = M.face d) :
    let e := M.face d
    let master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    master.Nodup ∧
    (∀ j ∈ [d,e], ∀ y ∈ chainYs (stem j), y ∉ master) ∧
    (∀ y ∈ (fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld, y ∉ master) ∧
    (∀ j ∈ [d,e], (chainYs (stem j)).Nodup) ∧
    ((fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld).Nodup ∧
    (∀ j ∈ [d,e], ∀ y ∈ chainYs (stem j), y ∉ (fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld) := by
  intro e master
  have col := W.coloured
  obtain ⟨nd2,inB,vde,-,-,-,-,-,-,-,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d b rr
  have dB := inB d List.mem_cons_self
  have eB := inB e (List.mem_cons_of_mem _ List.mem_cons_self)
  have ed : e ≠ d := fun h => by simp at nd2; exact nd2 h.symm
  -- the slots
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys W.ends
    W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set S := shapeSlots M with hS
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ S := fun k j hk hj => mem_shapeSlots M k j hk hj
  set parts : List ((ℕ × ℕ) × List ℕ) :=
    [((0,d),linkLegs (root d) (stem d)),((0,e),linkLegs (root e) (stem e)),((1,d),P (1,d)),((1,e),P (1,e)),
      ((2,d),P (2,d)),((2,e),P (2,e))] with hparts
  have hslots : (parts.map Prod.fst).Nodup := by
    have h₁ : d ≠ e := Ne.symm ed
    simp [hparts,h₁,Ne.symm h₁]
  have hin : ∀ p ∈ parts, p.1 ∈ S := by
    intro p hp
    simp only [hparts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact slotIn 0 d (by omega) dB
    · exact slotIn 0 e (by omega) eB
    · exact slotIn 1 d (by omega) dB
    · exact slotIn 1 e (by omega) eB
    · exact slotIn 2 d (by omega) dB
    · exact slotIn 2 e (by omega) eB
  have hsub : ∀ p ∈ parts, p.2.Subperm (P p.1) := by
    intro p hp
    simp only [hparts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.Subperm.refl _
  have key := nodup_of_slots P S ndG parts hslots hin hsub
  have flat : parts.flatMap Prod.snd = master := by
    simp only [hparts,List.flatMap_cons,List.flatMap_nil,List.append_nil,hP,shapePiece,master,List.append_assoc]
  have inG : ∀ x ∈ master, x ∈ S.flatMap P := fun x hx => by
    rw [← flat] at hx
    obtain ⟨p,hp,hx'⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨p.1,hin p hp,(hsub p hp).subset hx'⟩
  have ysO : ∀ j ∈ M.blackDarts, ∀ y ∈ chainYs (stem j), y ∈ O := fun j hj y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_left _ hy⟩
  have leafO : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ leafOld f, y ∈ O := fun j hj f hf y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have twoB : ∀ j ∈ [d,e], j ∈ M.blackDarts := inB
  have ndOld : ((fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld).Nodup := by
    obtain ⟨l,pl,sl⟩ := nd2.subperm inB
    have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
  refine ⟨flat ▸ key,fun j hj y hy hm => sepG y (inG y hm) (ysO j (twoB j hj) y hy),
    fun y hy hm => ?_,fun j hj => W.stemYs j (twoB j hj),ndOld,fun j hj y hy hm => ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
      exact sepG y (inG y hm) (leafO d dB f hf y hy)
    · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
      exact sepG y (inG y hm) (leafO e eB f hf y hy)
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hm
      exact W.stemOld j (twoB j hj) d dB f hf y hy hm
    · obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hm
      exact W.stemOld j (twoB j hj) e eB f hf y hy hm

/-- **The separation hypotheses of the pass of the corner of `d` at a black leaf petal whose hub has degree two**
(Lemma 14.9): the host ribbon written by the corner and the ribbons of the fringe leaves after it are distinct; the
corner leg and the host ribbon read by the corner are not among them; the legs and `Y` ribbons of the stem of `d` are
not inside the path. -/
theorem digon_pass_sep {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (rr : M.rot (M.rot (M.face d)) = M.face d) :
    (hostName (M.name d) :: (fringe d).flatMap leafRibbons).Nodup ∧
    linkEnd (root d) (stem d) ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    hostIn d ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    (∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∉ hostName (M.name d) :: pathInternal (fringe d)) := by
  obtain ⟨-,inB,-,fe,-,-,-,-,-,-,-⟩ := blackDigon_darts T m hostIn legs physical old root stem fringe W d b rr
  have eB : M.face d ∈ M.blackDarts := inB _ (by simp)
  obtain ⟨ndM,ysOut,oldOut,-,ndOld,ysOld⟩ :=
    blackDigon_separation T m hostIn legs physical old root stem fringe W d b rr
  have inE : hostIn d ∈ hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut := by
    have := hostPath_ins (fringe (M.face d)) _ _ (W.paths _ eB)
    rw [fe] at this
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  set master := linkLegs (root d) (stem d) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++
      ((fringe (M.face d)).flatMap fun f => linkLegs f.leg f.links) with hmaster
  have ndOd : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have oldOutD : ∀ y ∈ (fringe d).flatMap leafOld, y ∉ master := fun y hy => oldOut y (List.mem_append_left _ hy)
  -- the ribbons of the path
  have big : ((hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
      (fringe d).flatMap (fun f => linkLegs f.leg f.links))) ++ (fringe d).flatMap leafOld).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_iff_count_le_one.mpr fun x =>
      le_trans ?_ (List.nodup_iff_count_le_one.mp ndM x),ndOd,fun a ha b hb e => ?_⟩
    · simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
    · subst e
      refine oldOutD a hb ?_
      rw [hmaster]
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self)))
      · rcases List.mem_append.mp ha with ha | ha
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ ha))))
        · exact List.mem_append_left _ (List.mem_append_right _ ha)
  have pPath : (hostName (M.name d) :: (fringe d).flatMap leafRibbons).Perm
      ((hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
        (fringe d).flatMap (fun f => linkLegs f.leg f.links))) ++ (fringe d).flatMap leafOld) := by
    refine (List.Perm.cons _ (leafRibbons_split (fringe d))).trans ?_
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  have clsPath : ∀ x ∈ hostName (M.name d) :: (fringe d).flatMap leafRibbons,
      (x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ∨
        x ∈ (fringe d).flatMap (fun f => linkLegs f.leg f.links)) ∨ x ∈ (fringe d).flatMap leafOld := by
    intro x hx
    have := pPath.subset hx
    simp only [List.mem_append,List.mem_cons] at this ⊢
    tauto
  have inMaster : ∀ x, (x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ∨
      x ∈ (fringe d).flatMap (fun f => linkLegs f.leg f.links)) → x ∈ master := by
    intro x hx
    rw [hmaster]
    rcases hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  -- the pieces apart from the path
  have sub2 : ∀ L₁ : List ℕ, (∀ x, (L₁ ++ ((hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (fringe d).flatMap (fun f => linkLegs f.leg f.links))).count x ≤ master.count x) →
      ∀ x ∈ L₁, x ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons := by
    intro L₁ h x hx hp
    have nd := List.nodup_iff_count_le_one.mpr fun y => le_trans (h y) (List.nodup_iff_count_le_one.mp ndM y)
    rcases clsPath x hp with hq | hq
    · exact (List.nodup_append.mp nd).2.2 x hx x (List.mem_append.mpr hq) rfl
    · exact oldOutD x hq (by
        have := List.count_pos_iff.mpr (List.mem_append_left _ hx : x ∈ L₁ ++
          ((hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
            (fringe d).flatMap (fun f => linkLegs f.leg f.links)))
        exact List.count_pos_iff.mp (lt_of_lt_of_le this (h x)))
  have apA := sub2 (linkLegs (root d) (stem d)) fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have apE := sub2 (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  refine ⟨pPath.nodup_iff.mpr big,apA _ (linkEnd_mem _ _),apE _ inE,fun x hx hp => ?_⟩
  have hp' : x ∈ hostName (M.name d) :: (fringe d).flatMap leafRibbons := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((pathInternal_sublist _).subset hp)
  rcases List.mem_append.mp hx with hx | hx
  · exact apA x hx hp'
  · rcases clsPath x hp' with hq | hq
    · exact ysOut d (by simp) x hx (inMaster x hq)
    · exact ysOld d (by simp) x hx (List.mem_append_left _ hq)

end SymPlGH.Record.Direct
