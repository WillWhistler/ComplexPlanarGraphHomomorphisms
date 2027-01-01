module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBNodes
public import SymPlGH.Even.Direct.Degree.DegreeTwoCopyRotB

/-!
# The state after a degree-two move whose neighbour `x` has degree two

See Section 14. `ReplayTable.tag0WriteB_written`: the drawing written by
`tag0WriteB` writes the live map after the cut. The black darts after the cut are the black survivors with
their stems; the dart before `dx` in the black face receives the fringe leaves of `dx` and `dz` after its own;
every host ribbon read by a corner and every old node is renamed by the two contractions; the merged vertex
keeps the COPY node of `x'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Every fringe leaf after the move is a fringe leaf before it, renamed at the host ribbon it reads. -/
theorem tagB_fringeSrc {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringeB M hostIn stem fringe d k,
      ∃ j ∈ M.blackDarts, ∃ g ∈ fringe j, f = { g with hostIn := renameB M hostIn stem d g.hostIn } := by
  have leafFix := keptB_leaf T M m hostIn legs physical old root stem fringe W d z one
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,-⟩ := D
  intro k hk f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have oB := (tagB_survivor W.coloured z step hk).2.1
  rcases List.mem_append.mp hg with hg | hg
  · exact ⟨_,oB,g,hg,leafFix _ oB g hg⟩
  · split_ifs at hg with hc
    · rcases List.mem_append.mp hg with hg | hg
      · exact ⟨_,dxB,g,hg,leafFix _ dxB g hg⟩
      · exact ⟨_,dzB,g,hg,leafFix _ dzB g hg⟩
    · exact absurd hg List.not_mem_nil

/-- The COPY legs after the move are the roots of the corners at each vertex after the cut. -/
theorem tag0WriteB_copyLegs {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ v ∈ M'.vertexReps, (legsB M legs d v).Perm ((M'.blackDarts.filter fun k => M'.vertex k = v).map
      fun k => root ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,vzx,vzx',vxx',-,vface,vdz,-,-,mates⟩ := D
  have onlyX := tagB_onlyX col legs root W.copyLegs dxB one
  obtain ⟨alt,blt,vab,vda,vdb⟩ := z.mates col
  have hBmap := tagB_survivors col z step
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by
    intro o; simp [hBk]
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  have kInfo : ∀ k ∈ M'.blackDarts, k < M'.count ∧ S.getD k 0 ∈ Bk := fun k hk =>
    have h := tagB_survivor col z step hk
    ⟨h.1,(memBk _).mpr h.2⟩
  have BkS : ∀ o ∈ Bk, o ∈ S := fun o ho =>
    tagB_inCrosswalk col z ((memBk o).mp ho).1 ((memBk o).mp ho).2.1 ((memBk o).mp ho).2.2
  have idxBack : ∀ o ∈ S, S.getD (S.idxOf o) 0 = o := fun o ho => getD_idxOf ho
  have mergedIff : ∀ t, (M.vertex t = M.vertex (M.pair d) ∨ M.vertex t = M.vertex (M.pair (M.rot d))) ↔
      (M.vertex t = M.vertex dx ∨ M.vertex t = M.vertex dx') := by
    intro t
    rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · rw [vface,e₁,e₂]; tauto
    · rw [vface,e₁,e₂]
  have classAt : ∀ t, M.vertex t = M.vertex (M.pair d) ∨ M.vertex t = M.vertex (M.pair (M.rot d)) →
      M.cutClass d t = M.vertex (M.pair d) := by
    intro t ht
    unfold cutClass
    rcases ht with h | h
    · rw [h]; simp [vab]
    · exact ite_eq_left_iff.mpr (fun hn => absurd h hn)
  have classAway : ∀ t, M.vertex t ≠ M.vertex (M.pair (M.rot d)) → M.cutClass d t = M.vertex t := fun t h =>
    ite_eq_right_iff.mpr (fun h' => absurd h' h)
  have dx'lt := ((M.mem_blackDarts _).mp dx'B).1
  intro v hv
  obtain ⟨vlt,vrep⟩ : v < M'.count ∧ M'.vertex v = v := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv
  have oS : S.getD v 0 ∈ S := step.getD_mem v vlt
  have oNotZ : M.vertex (S.getD v 0) ≠ M.vertex dz := by rw [vdz]; exact survivor_vertex col z oS
  have oLt : S.getD v 0 < M.count := (mem_dartCrosswalk.mp oS).1
  -- the vertex of the kept COPY node
  obtain ⟨c₀,hc₀,c₀rep,memIff⟩ : ∃ c₀, legsB M legs d v = legs c₀ ∧ c₀ ∈ M.vertexReps ∧
      ∀ x, (x ∈ Bk ∧ M.cutClass d x = M.cutClass d (S.getD v 0)) ↔ (x ∈ M.blackDarts ∧ M.vertex x = c₀) := by
    unfold legsB
    by_cases hm : M.cutClass d (S.getD v 0) = M.vertex (M.pair d)
    · refine ⟨M.vertex dx',ite_eq_left_iff.mpr fun h => absurd hm h,col.vertex_mem_reps _ dx'lt,fun x => ⟨?_,?_⟩⟩
      · rintro ⟨hx,cx⟩
        obtain ⟨xB,xz,xx⟩ := (memBk x).mp hx
        rw [hm] at cx
        have mx : M.vertex x = M.vertex (M.pair d) ∨ M.vertex x = M.vertex (M.pair (M.rot d)) := by
          by_contra n
          rw [not_or] at n
          rw [classAway x n.2] at cx
          exact n.1 cx
        rcases (mergedIff x).mp mx with v' | v'
        · exact absurd (onlyX x xB v') xx
        · exact ⟨xB,v'⟩
      · rintro ⟨xB,vx⟩
        refine ⟨(memBk x).mpr ⟨xB,fun e => vzx' (by rw [← e,vx]),fun e => vxx' (by rw [← e,vx])⟩,?_⟩
        rw [hm]
        exact classAt x ((mergedIff x).mpr (Or.inr vx))
    · have om : ¬(M.vertex (S.getD v 0) = M.vertex (M.pair d) ∨ M.vertex (S.getD v 0) = M.vertex (M.pair (M.rot d))) :=
        fun h => hm (classAt _ h)
      rw [not_or] at om
      have co := classAway _ om.2
      refine ⟨M.vertex (S.getD v 0),by rw [ite_eq_right_iff.mpr (fun h => absurd h hm),co],
        col.vertex_mem_reps _ oLt,fun x => ⟨?_,?_⟩⟩
      · rintro ⟨hx,cx⟩
        obtain ⟨xB,-,-⟩ := (memBk x).mp hx
        rw [co] at cx
        by_cases mx : M.vertex x = M.vertex (M.pair d) ∨ M.vertex x = M.vertex (M.pair (M.rot d))
        · rw [classAt x mx] at cx; exact absurd cx.symm om.1
        · rw [not_or] at mx
          rw [classAway x mx.2] at cx
          exact ⟨xB,cx⟩
      · rintro ⟨xB,vx⟩
        have mx : ¬(M.vertex x = M.vertex (M.pair d) ∨ M.vertex x = M.vertex (M.pair (M.rot d))) := by
          rw [vx]; exact fun h => h.elim om.1 om.2
        rw [not_or] at mx
        refine ⟨(memBk x).mpr ⟨xB,fun e => oNotZ (by rw [← vx,e]),fun e => by
          rcases (mergedIff x).mpr (Or.inl (by rw [e])) with h | h
          · exact mx.1 h
          · exact mx.2 h⟩,?_⟩
        rw [classAway x mx.2,co,vx]
  rw [hc₀]
  refine (W.copyLegs c₀ c₀rep).trans ?_
  have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map fun k => S.getD k 0).Perm
      (M.blackDarts.filter fun i => M.vertex i = c₀) := by
    refine (List.perm_ext_iff_of_nodup ?_ (M.blackDarts_nodup.filter _)).mpr fun x => ?_
    · refine List.Nodup.map_on (fun a ha b hb e => ?_) (M'.blackDarts_nodup.filter _)
      have al := (kInfo a (List.mem_filter.mp ha).1).1
      have bl := (kInfo b (List.mem_filter.mp hb).1).1
      rw [← step.idxOf_getD nd a al,← step.idxOf_getD nd b bl,e]
    · simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
      refine Iff.trans ?_ (memIff x)
      constructor
      · rintro ⟨k,⟨hk,vk⟩,rfl⟩
        refine ⟨(kInfo k hk).2,(cut_vertex col col' z step (BkS _ (kInfo k hk).2) oS).mp ?_⟩
        rw [step.idxOf_getD nd k (kInfo k hk).1,step.idxOf_getD nd v vlt,vk,vrep]
      · rintro ⟨hx,cx⟩
        have xS := BkS x hx
        refine ⟨S.idxOf x,⟨?_,?_⟩,idxBack x xS⟩
        · rw [← hBmap] at hx
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
          rw [step.idxOf_getD nd k (kInfo k hk).1]; exact hk
        · have := (cut_vertex col col' z step xS oS).mpr cx
          rw [step.idxOf_getD nd v vlt,vrep] at this
          exact this
  have := key.map root
  rw [List.map_map] at this
  exact this.symm

/-- The host paths after the move: the dart before `dx` runs through its own fringe leaves and those of `dx`
and `dz` to the corner of `dx'`; every other survivor keeps its host path. -/
theorem tag0WriteB_paths {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, HostPath (hostName (M'.name k)) (fringeB M hostIn stem fringe d k)
      (hostInB M hostIn stem d (M'.face k)) := by
  unfold fringeB hostInB
  have col := W.coloured
  have K₀ := keptB_of_written T M m hostIn legs physical old root stem fringe W d z one
  obtain ⟨sZ,-,-,-,-,-,-,sCx,-,fixedX,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  have D := tagB_darts col z
  dsimp only at D sZ sCx fixedX
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',facedx,-,-,-,whiteMate,mates⟩ := D
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set ρ := renameB M hostIn stem d with hρ
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  have dxlt := ((M.mem_blackDarts _).mp dxB).1
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  have ρfixLeaf : ∀ j ∈ M.blackDarts, ∀ g ∈ fringe j, ∀ e ∈ leafRibbons g, ρ e = e := fun j hj g hg e he =>
    (K₀.1 j hj g hg e he).rename
  have faceInj : ∀ a b, a < M.count → b < M.count → M.face a = M.face b → a = b := by
    intro a b ha hb e
    have := col.rotInj _ (col.pairLt a ha) _ (col.pairLt b hb) e
    rw [← col.pairPair a ha,this,col.pairPair b hb]
  have pairsMem : ∀ j e, e ∈ (stemPairs (hostIn j) (hostName (M.name j)) (stem j)).map Prod.snd →
      e = hostName (M.name j) ∨ e ∈ chainYs (stem j) := by
    intro j e he
    simp only [stemPairs,List.map_cons,List.map_map,List.mem_cons,List.mem_map,Function.comp_def] at he
    rcases he with h | ⟨l,hl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  intro k hk
  obtain ⟨klt,oB,oz,ox⟩ := tagB_survivor col z step hk
  have oS := tagB_inCrosswalk col z oB oz ox
  have olt := (mem_dartCrosswalk.mp oS).1
  have kidx : S.idxOf (S.getD k 0) = k := step.idxOf_getD nd k klt
  have nameFix : ρ (hostName (M.name (S.getD k 0))) = hostName (M.name (S.getD k 0)) :=
    (K₀.2.2 _ oB oz ox).2.rename
  rw [step.name k klt]
  by_cases hc : M.face (S.getD k 0) = dx
  · have fa := LiveMap.DegreeTwoAt.face_after col z step _ olt (mem_dartCrosswalk.mp oS).2 hc
    rw [kidx] at fa
    rw [fa,getD_idxOf (tagB_inCrosswalk col z dx'B (Ne.symm dzx') (Ne.symm dxx'))]
    simp only [hc,↓reduceIte,List.map_append]
    have p₁ := hostPath_hostIn ρ _ _ _ (W.paths _ oB) (ρfixLeaf _ oB)
    have p₂ := hostPath_hostIn ρ _ _ _ (W.paths dx dxB) (ρfixLeaf dx dxB)
    have p₃ := hostPath_hostIn ρ _ _ _ (W.paths dz dzB) (ρfixLeaf dz dzB)
    rw [nameFix,hc] at p₁
    rw [facedx] at p₂
    have inXz : hostIn dx ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd :=
      (fixedX _ List.mem_cons_self).2
    have nameXz : hostName (M.name dx) ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd :=
      (fixedX _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have inXx : hostIn dx ∉ (stemPairs (hostIn dx) (hostName (M.name dx)) (stem dx)).map Prod.snd := by
      intro h
      rcases pairsMem dx _ h with h | h
      · exact (List.nodup_cons.mp sCx).1 (by rw [h]; exact List.mem_cons_self)
      · exact (List.nodup_cons.mp sCx).1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    have inZz : hostIn dz ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
      intro h
      rcases pairsMem dz _ h with h | h
      · exact (List.nodup_cons.mp sZ).1 (by rw [h]; exact List.mem_cons_self)
      · exact (List.nodup_cons.mp sZ).1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    have eX : ρ (hostIn dx) = ρ (hostName (M.name dx)) := by
      show mergeRename _ (mergeRename _ (hostIn dx)) = mergeRename _ (mergeRename _ (hostName (M.name dx)))
      rw [mergeRename_off_snd _ _ inXz,mergeRename_off_snd _ _ nameXz,mergeRename_off_snd _ _ inXx]
      exact (mergeRename_head (hostIn dx) (hostName (M.name dx)) _ :
        mergeRename (stemPairs (hostIn dx) (hostName (M.name dx)) (stem dx)) (hostName (M.name dx)) = hostIn dx).symm
    have eZ : ρ (hostIn dz) = ρ (hostName (M.name dz)) := by
      show mergeRename _ (mergeRename _ (hostIn dz)) = mergeRename _ (mergeRename _ (hostName (M.name dz)))
      have hz : mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) (hostName (M.name dz)) =
          hostIn dz := mergeRename_head _ _ _
      rw [mergeRename_off_snd _ _ inZz,hz]
    rw [eX] at p₁
    rw [eZ] at p₂
    exact hostPath_append _ _ _ _ _ p₁ (hostPath_append _ _ _ _ _ p₂ p₃)
  · have fB : M.face (S.getD k 0) ∈ M.blackDarts :=
      (M.mem_blackDarts _).mpr ⟨col.rotLt _ (col.pairLt _ olt),by
        rw [col.blackFace _ olt]; exact ((M.mem_blackDarts _).mp oB).2⟩
    have fz : M.face (S.getD k 0) ≠ dz := fun e => ox (faceInj _ _ olt dxlt (by rw [e,facedx]))
    have fS := tagB_inCrosswalk col z fB fz hc
    have notWhite : M.face (S.getD k 0) ≠ M.pair dz := fun e => by
      have := ((M.mem_blackDarts _).mp fB).2; rw [e,whiteMate] at this; cases this
    have fa : M.face (S.getD k 0) ≠ M.pair d := by
      rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [← e₁]; exact notWhite
      · rw [← e₂]; exact hc
    have fb : M.face (S.getD k 0) ≠ M.pair (M.rot d) := by
      rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [← e₂]; exact hc
      · rw [← e₁]; exact notWhite
    have cf := cut_face col z step oS fa fb
    rw [kidx] at cf
    rw [cf,getD_idxOf fS]
    simp only [hc,↓reduceIte,List.append_nil]
    have p₁ := hostPath_hostIn ρ _ _ _ (W.paths _ oB) (ρfixLeaf _ oB)
    rwa [nameFix] at p₁

/-- The old ribbons of the fringe leaves after the move are distinct. -/
theorem tag0WriteB_leafOlds {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.blackDarts.flatMap fun i =>
      (fringeB M hostIn stem fringe d i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup := by
  have col := W.coloured
  have leafFix := keptB_leaf T M m hostIn legs physical old root stem fringe W d z one
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-⟩ := D
  obtain ⟨p,pB,pdz,pdx,hp,pUniq⟩ := tagB_before col z
  have hBmap := tagB_survivors col z step
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by
    intro o; simp [hBk]
  have dzx : dz ≠ dx := fun e => vzx (by rw [e])
  have permB : M.blackDarts.Perm ([dz,dx] ++ Bk) :=
    perm_split M.blackDarts [dz,dx] M.blackDarts_nodup (by simp [dzx]) (by
      intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl | rfl <;> assumption)
  have inner : ∀ k ∈ M'.blackDarts, (fringeB M hostIn stem fringe d k).flatMap
      (fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]) =
      (fringe (S.getD k 0)).flatMap leafOld ++ (if M.face (S.getD k 0) = dx then
        (fringe dx).flatMap leafOld ++ (fringe dz).flatMap leafOld else []) := by
    intro k hk
    have oB := (tagB_survivor col z step hk).2.1
    unfold fringeB
    rw [List.flatMap_map,List.flatMap_append]
    congr 1
    · exact List.flatMap_congr fun g hg => by rw [leafFix _ oB g hg]; rfl
    · split_ifs
      · rw [List.flatMap_append]
        congr 1
        · exact List.flatMap_congr fun g hg => by rw [leafFix dx dxB g hg]; rfl
        · exact List.flatMap_congr fun g hg => by rw [leafFix dz dzB g hg]; rfl
      · rfl
  rw [List.flatMap_congr inner]
  have e₁ : (M'.blackDarts.flatMap fun k => (fringe (S.getD k 0)).flatMap leafOld ++
      (if M.face (S.getD k 0) = dx then (fringe dx).flatMap leafOld ++ (fringe dz).flatMap leafOld else [])) =
      Bk.flatMap fun o => (fringe o).flatMap leafOld ++
        (if M.face o = dx then (fringe dx).flatMap leafOld ++ (fringe dz).flatMap leafOld else []) := by
    rw [← hBmap,List.flatMap_map]
  rw [e₁]
  have e₂ := flatMap_ite_single (fun o => M.face o = dx) ((fringe dx).flatMap leafOld ++ (fringe dz).flatMap leafOld)
    p Bk ((memBk p).mpr ⟨pB,pdz,pdx⟩) (M.blackDarts_nodup.filter _) (fun o ho e => pUniq o ((memBk o).mp ho).1 e) hp
  have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
  refine (List.Perm.nodup_iff ?_).mp big
  refine (permB.flatMap_right _).trans ?_
  refine List.Perm.trans ?_ (List.flatMap_append_perm Bk _ _)
  rw [e₂]
  rw [List.perm_iff_count]; intro y
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append]
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after a degree-two move whose neighbour `x` has degree two** (Section 14): the drawing
written by `tag0WriteB` writes the live map after the cut. The black darts after the cut are the black
survivors with their stems; the dart before `dx` in the black face receives the fringe leaves of `dx` and
`dz` after its own; every host ribbon read by a corner and every old node is renamed by the two
contractions; the merged vertex keeps the COPY node of `x'`. -/
theorem tag0WriteB_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag0WriteB M hostIn root stem d m) (hostInB M hostIn stem d) (legsB M legs d)
      (physicalB T M M' hostIn root stem fringe d) (old.map (renameNode (renameB M hostIn stem d)))
      (fun k => root ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))
      (fun k => stem ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)) (fringeB M hostIn stem fringe d) := by
  have col := W.coloured
  have K₀ := keptB_of_written T M m hostIn legs physical old root stem fringe W d z one
  have src := tagB_fringeSrc T M M' m hostIn legs physical old root stem fringe W d z one step
  have surv := fun k (hk : k ∈ M'.blackDarts) => tagB_survivor col z step hk
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  refine { wf := (T.tag0WriteB_value M m hostIn legs physical old root stem fringe W d z one).2
           coloured := col'
           shored := sh'
           nodes := tag0WriteB_nodes T M M' m hostIn legs physical old root stem fringe W d z one col' step
           phys := List.Perm.refl _
           ends := ?_
           copyLegs := tag0WriteB_copyLegs T M M' m hostIn legs physical old root stem fringe W d z one col' step
           copy_rot := tag0WriteB_copyRot col col' z step W.copy_rot one
           paths := tag0WriteB_paths T M M' m hostIn legs physical old root stem fringe W d z one step
           chains := ?_
           leaves := ?_
           hostWord := ?_
           hostOutWord := ?_
           stemOld := ?_
           stemYs := ?_
           stemsApart := ?_
           leafOlds := tag0WriteB_leafOlds T M M' m hostIn legs physical old root stem fringe W d z one step }
  · intro k hk
    obtain ⟨klt,oB,-⟩ := surv k hk
    show linkEnd _ _ = legName (M'.name k)
    rw [step.name k klt]; exact W.ends _ oB
  · intro k hk
    obtain ⟨klt,oB,oz,ox⟩ := surv k hk
    show ChainWords _ _ _ (T.L.strand (M'.shore k)) _ _
    rw [step.shore k klt]
    exact KeptB.chain T m W.wf _ _ _ (K₀.2.1 _ oB oz ox) (W.chains _ oB)
  · intro k hk f hf
    obtain ⟨j,hj,g,hg,rfl⟩ := src k hk f hf
    obtain ⟨l1,l2,l3,l4,l5⟩ := W.leaves j hj g hg
    have inp : g.input ∈ leafRibbons g := by simp [leafRibbons]
    have wi := (K₀.1 j hj g hg _ inp).word T m W.wf
    refine ⟨l1,l2,KeptB.chain T m W.wf _ _ _ (fun e he => K₀.1 j hj g hg e (by
      simp only [leafRibbons,List.mem_cons]; exact Or.inr (Or.inr he))) l3,?_,?_⟩
    · show ∀ a ∈ macroWord _ g.input, _
      rw [wi]; exact l4
    · show PathChain _ _ (macroWord _ g.input)
      rw [wi]; exact l5
  · intro k hk
    obtain ⟨klt,oB,oz,ox⟩ := surv k hk
    rw [step.name k klt,((K₀.2.2 _ oB oz ox).2).word T m W.wf]
    exact W.hostWord _ oB
  · intro k hk f hf
    obtain ⟨j,hj,g,hg,rfl⟩ := src k hk f hf
    show macroWord _ g.hostOut = _
    rw [(K₀.1 j hj g hg _ (by simp [leafRibbons])).word T m W.wf]
    exact W.hostOutWord j hj g hg
  · intro i hi j hj f hf y hy
    obtain ⟨j',hj',g,hg,rfl⟩ := src j hj f hf
    exact W.stemOld _ (surv i hi).2.1 j' hj' g hg y hy
  · intro k hk
    exact W.stemYs _ (surv k hk).2.1
  · intro i hi j hj vne y hy hy'
    obtain ⟨il,iB,iz,ix⟩ := surv i hi
    obtain ⟨jl,jB,jz,jx⟩ := surv j hj
    refine W.stemsApart _ iB _ jB (fun v => vne ?_) y hy hy'
    have c : M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD i 0) =
        M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD j 0) := by unfold cutClass; rw [v]
    have := (cut_vertex col col' z step (tagB_inCrosswalk col z iB iz ix) (tagB_inCrosswalk col z jB jz jx)).mpr c
    rwa [step.idxOf_getD nd i il,step.idxOf_getD nd j jl] at this

end ReplayTable

end SymPlGH.Record.Direct
