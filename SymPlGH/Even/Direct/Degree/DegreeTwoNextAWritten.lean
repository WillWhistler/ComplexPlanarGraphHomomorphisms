module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAWords

/-!
# The clauses of the written data after the degree-two move of case A

See Section 14. The stems after the move end at the corner legs
(`ends_a`); the host path of every dart after the cut runs through its fringe leaves, the dart before `dx` through the
shifted passed leaves, to the host ribbon read by the next corner (`paths_a`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The stems after the move of case A end at the corner legs.** -/
theorem ends_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, linkEnd (rootA M hostIn legs root stem fringe d b k) (stemA M hostIn legs root stem fringe d b k) =
      legName (M'.name k) := by
  intro k hk
  obtain ⟨klt,oB,-,-⟩ := tagB_survivor W.coloured z step hk
  rw [step.name k klt]
  show _ = legName (M.name (srcA M d k))
  by_cases h₀ : srcA M d k = M.face (M.degreeTwoBlack d)
  · rw [rootA_dx' _ _ _ _ _ _ _ _ _ h₀,stemA_dx' _ _ _ _ _ _ _ _ _ h₀,h₀]; rfl
  by_cases cx : M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []
  · rw [rootA_x _ _ _ _ _ _ _ _ _ h₀ cx,stemA_x _ _ _ _ _ _ _ _ _ h₀ cx,linkEnd_clearPrefix]
    exact W.ends _ oB
  by_cases cx' : M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ []
  · rw [rootA_x' _ _ _ _ _ _ _ _ _ h₀ cx cx',stemA_x' _ _ _ _ _ _ _ _ _ h₀ cx cx',linkEnd_clearPrefix]
    exact W.ends _ oB
  · rw [rootA_else _ _ _ _ _ _ _ _ _ h₀ cx cx',stemA_else _ _ _ _ _ _ _ _ _ h₀ cx cx']
    exact W.ends _ oB

/-- The passed path of case A is a host path from the host ribbon written by the corner of `x` to the host ribbon read by
the corner of `x'` after the contraction of `z`. -/
theorem tag0PathA_path (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) :
    HostPath (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (tag0PathA M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d))) (hostIn (M.face (M.degreeTwoBlack d)))) := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,-,-,-,-,facedx,-,-,rr,-,-⟩ := D
  have K₀ := keptZ_of_written T M m hostIn legs physical old root stem fringe W d dzB rr
  have p₁ := W.paths _ dxB
  rw [facedx] at p₁
  have p₂ := hostPath_hostIn (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
    (stem (M.degreeTwoBlack d)))) _ _ _ (W.paths _ dzB) (fun f hf x hx => (K₀.1 _ dzB f hf x hx).rename)
  have hz : mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))) (hostName (M.name (M.degreeTwoBlack d))) = hostIn (M.degreeTwoBlack d) :=
    mergeRename_head _ _ _
  rw [hz] at p₂
  exact hostPath_append _ _ _ _ _ p₁ p₂

/-- **The host paths after the move of case A.** -/
theorem paths_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, HostPath (hostName (M'.name k)) (fringeA M hostIn stem fringe d b k)
      (hostInA M hostIn stem fringe d (M'.face k)) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',facedx,-,-,-,whiteMate,mates⟩ := D
  obtain ⟨-,-,-,-,-,-,-,dx'out,dx'lt⟩ := z.facts col
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have dxlt := ((M.mem_blackDarts _).mp dxB).1
  have dzlt := ((M.mem_blackDarts _).mp dzB).1
  have dzx' : M.degreeTwoBlack d ≠ M.face (M.degreeTwoBlack d) := fun e => vzx' (congrArg M.vertex e)
  have dxx' : M.pair (M.rot (M.degreeTwoBlack d)) ≠ M.face (M.degreeTwoBlack d) := fun e => vxx' (congrArg M.vertex e)
  have faceInj : ∀ a c, a < M.count → c < M.count → M.face a = M.face c → a = c := by
    intro a c ha hc e
    have := col.rotInj _ (col.pairLt a ha) _ (col.pairLt c hc) e
    rw [← col.pairPair a ha,this,col.pairPair c hc]
  have dx'S := tagB_inCrosswalk col z dx'B (Ne.symm dzx') (Ne.symm dxx')
  have pathFs := T.tag0PathA_path M m hostIn legs physical old root stem fringe W d z
  intro k hk
  obtain ⟨klt,oB,oz,ox⟩ := tagB_survivor col z step hk
  have oS := tagB_inCrosswalk col z oB oz ox
  have olt := (mem_dartCrosswalk.mp oS).1
  have kidx : (dartCrosswalk M.count (M.vertexErased d)).idxOf ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) = k := step.idxOf_getD nd k klt
  rw [step.name k klt]
  show HostPath (hostName (M.name ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))) (fringe ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ++
    (if M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) = M.pair (M.rot (M.degreeTwoBlack d)) then shiftedA M hostIn stem fringe d b else [])) _
  have p₀ := W.paths _ oB
  by_cases hc : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) = M.pair (M.rot (M.degreeTwoBlack d))
  · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
    have fa := LiveMap.DegreeTwoAt.face_after col z step _ olt (mem_dartCrosswalk.mp oS).2 hc
    rw [kidx] at fa
    rw [fa]
    have hIn : hostInA M hostIn stem fringe d ((dartCrosswalk M.count (M.vertexErased d)).idxOf
        (M.face (M.degreeTwoBlack d))) = passIn (tag0PathA M hostIn stem fringe d)
          (hostIn (M.pair (M.rot (M.degreeTwoBlack d)))) (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) := by
      unfold hostInA srcA
      rw [getD_idxOf dx'S]
      exact ite_eq_left_iff.mpr fun h => absurd rfl h
    rw [hIn]
    rw [hc] at p₀
    refine hostPath_append _ _ _ _ _ p₀ ?_
    unfold shiftedA passIn
    by_cases hfs : tag0PathA M hostIn stem fringe d = []
    · rw [ite_eq_left_iff.mpr fun h => absurd hfs h,ite_eq_left_iff.mpr fun h => absurd hfs h]; rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hfs,ite_eq_right_iff.mpr fun h => absurd h hfs]
      exact hostPath_shift _ _ _ _ _ (by simpa using hfs) (hostPath_renameLeaf _ _ _ _ pathFs)
  · rw [ite_eq_right_iff.mpr fun h => absurd h hc,List.append_nil]
    have fB : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ∈ M.blackDarts :=
      (M.mem_blackDarts _).mpr ⟨col.rotLt _ (col.pairLt _ olt),by
        rw [col.blackFace _ olt]; exact ((M.mem_blackDarts _).mp oB).2⟩
    have fz : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ≠ M.degreeTwoBlack d := fun e => ox (faceInj _ _ olt dxlt (by rw [e,facedx]))
    have fx' : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ≠ M.face (M.degreeTwoBlack d) := fun e => oz (faceInj _ _ olt dzlt e)
    have fS := tagB_inCrosswalk col z fB fz hc
    have notWhite : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ≠ M.pair (M.degreeTwoBlack d) := fun e => by
      have := ((M.mem_blackDarts _).mp fB).2; rw [e,whiteMate] at this; cases this
    have fa : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ≠ M.pair d := by
      rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [← e₁]; exact notWhite
      · rw [← e₂]; exact hc
    have fb : M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ≠ M.pair (M.rot d) := by
      rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [← e₂]; exact hc
      · rw [← e₁]; exact notWhite
    have cf := cut_face col z step oS fa fb
    rw [kidx] at cf
    rw [cf]
    have hIn : hostInA M hostIn stem fringe d ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))) =
        hostIn (M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)) := by
      unfold hostInA srcA
      rw [getD_idxOf fS]
      exact ite_eq_right_iff.mpr fun h => absurd h fx'
    rw [hIn]
    exact p₀

end ReplayTable

/-- The root after the move of case A of the dart read on the dart `o` before the cut. -/
def rootAt (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b o : ℕ) : ℕ :=
  if o = M.face (M.degreeTwoBlack d) then legName (M.name (M.face (M.degreeTwoBlack d)))
  else if M.vertex o = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ [] then
    clearLeg (revChain (chainXA M legs root d b)) (root o)
  else if M.vertex o = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ [] then
    clearLeg (revChain (chainX'A M legs root d b)) (root o)
  else root o

/-- The root after the move is the root at the source dart. -/
theorem rootA_eq_rootAt (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b k : ℕ) :
    rootA M hostIn legs root stem fringe d b k = rootAt M hostIn legs root stem fringe d b (srcA M d k) := rfl

/-- The new legs of a clearing chain are its old legs read through `clearLeg`. -/
theorem clearChain_legs : ∀ ts : List (ℕ × ℕ × ℕ), (ts.map (·.1)).Nodup →
    ts.map (·.2.1) = (ts.map (·.1)).map (clearLeg ts)
  | [], _ => rfl
  | (o,f,w) :: ts, nd => by
      have nd' := List.nodup_cons.mp nd
      simp only [List.map_cons,clearLeg_cons_self]
      congr 1
      rw [clearChain_legs ts nd'.2]
      refine List.map_congr_left fun r hr => ?_
      rw [clearLeg_cons_of_ne o f w r ts fun h => nd'.1 (h ▸ hr)]

/-- The new legs of a clearing chain are its old legs read through `clearLeg` of the chain in the plane clearing
order. -/
theorem revChain_legs (ts : List (ℕ × ℕ × ℕ)) (nd : (ts.map (·.1)).Nodup) :
    ts.map (·.2.1) = (ts.map (·.1)).map (clearLeg (revChain ts)) := by
  have h := clearChain_legs (revChain ts) (by rw [revChain_fst]; exact List.nodup_reverse.mpr nd)
  rw [revChain_new,revChain_fst,List.map_reverse] at h
  exact List.reverse_injective h

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The COPY legs after the move of case A** are the roots of the corners at each vertex after the cut. -/
theorem copy_legs_a (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ v ∈ M'.vertexReps, (legsA M hostIn legs root stem fringe d b v).Perm
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (rootA M hostIn legs root stem fringe d b)) := by
  have col := W.coloured
  obtain ⟨-,-,sX,sX',-,-,-,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',-,vface,vdz,-,-,mates⟩ := D
  obtain ⟨-,-,vab,-,-⟩ := z.mates col
  have hBmap := tagB_survivors col z step
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have ndOx : ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail).Nodup := (List.nodup_append.mp sX).1
  have ndOx' : ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail).Nodup :=
    (List.nodup_append.mp sX').1
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have dzx : dz ≠ dx := fun e => vzx (congrArg M.vertex e)
  have dzx' : dz ≠ dx' := fun e => vzx' (congrArg M.vertex e)
  have dxx' : dx ≠ dx' := fun e => vxx' (congrArg M.vertex e)
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx']) with hBo
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by intro o; simp [hBk]
  have memBo : ∀ o, o ∈ Bo ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx ∧ o ≠ dx' := by intro o; simp [hBo]
  have kInfo : ∀ k ∈ M'.blackDarts, k < M'.count ∧ S.getD k 0 ∈ Bk := fun k hk =>
    have h := tagB_survivor col z step hk
    ⟨h.1,(memBk _).mpr h.2⟩
  have BkS : ∀ o ∈ Bk, o ∈ S := fun o ho =>
    tagB_inCrosswalk col z ((memBk o).mp ho).1 ((memBk o).mp ho).2.1 ((memBk o).mp ho).2.2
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
  have mergedClass : ∀ t, M.cutClass d t = M.vertex (M.pair d) ↔ (M.vertex t = M.vertex dx ∨ M.vertex t = M.vertex dx') := by
    intro t
    refine ⟨fun h => ?_,fun h => classAt t ((mergedIff t).mpr h)⟩
    by_contra n
    have n' := mt (mergedIff t).mp n
    rw [not_or] at n'
    rw [classAway t n'.2] at h
    exact n'.1 h
  intro v hv
  obtain ⟨vlt,vrep⟩ : v < M'.count ∧ M'.vertex v = v := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv
  have oS : S.getD v 0 ∈ S := step.getD_mem v vlt
  have oNotZ : M.vertex (S.getD v 0) ≠ M.vertex dz := by rw [vdz]; exact survivor_vertex col z oS
  have oLt : S.getD v 0 < M.count := (mem_dartCrosswalk.mp oS).1
  -- the darts at `v` after the cut, read back
  have back : ∀ y, y ∈ (M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0) ↔
      y ∈ Bk ∧ M.cutClass d y = M.cutClass d (S.getD v 0) := by
    intro y
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨k,⟨hk,vk⟩,rfl⟩
      refine ⟨(kInfo k hk).2,(cut_vertex col col' z step (BkS _ (kInfo k hk).2) oS).mp ?_⟩
      rw [step.idxOf_getD nd k (kInfo k hk).1,step.idxOf_getD nd v vlt,vk,vrep]
    · rintro ⟨hy,cy⟩
      have yS := BkS y hy
      refine ⟨S.idxOf y,⟨?_,?_⟩,getD_idxOf yS⟩
      · rw [← hBmap] at hy
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
        rw [step.idxOf_getD nd k (kInfo k hk).1]; exact hk
      · have := (cut_vertex col col' z step yS oS).mpr cy
        rw [step.idxOf_getD nd v vlt,vrep] at this
        exact this
  have ndBack : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Nodup := by
    refine List.Nodup.map_on (fun a ha c hc e => ?_) (M'.blackDarts_nodup.filter _)
    have al := (kInfo a (List.mem_filter.mp ha).1).1
    have cl := (kInfo c (List.mem_filter.mp hc).1).1
    rw [← step.idxOf_getD nd a al,← step.idxOf_getD nd c cl,e]
  have target : (M'.blackDarts.filter fun k => M'.vertex k = v).map (rootA M hostIn legs root stem fringe d b) =
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).map
        (rootAt M hostIn legs root stem fringe d b) := by
    rw [List.map_map]; rfl
  rw [target]
  by_cases hm : M.cutClass d (S.getD v 0) = M.vertex (M.pair d)
  · -- the merged vertex
    have lA : legsA M hostIn legs root stem fringe d b v = legName (M.name dx') ::
        (clearOthers (stem dx') ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (chainX'A M legs root d b) ++
          clearOthers (stemXA M hostIn stem fringe d b) ((rotateAt (root dx) (legs (M.vertex dx))).tail) (chainXA M legs root d b)) := by
      unfold legsA srcA; exact ite_eq_left_iff.mpr fun h => absurd hm h
    rw [lA]
    refine List.Perm.trans (List.Perm.cons _ List.perm_append_comm) ?_
    set BX := Bo.filter fun o => decide (M.vertex o = M.vertex dx) with hBX
    set BX' := Bo.filter fun o => decide (M.vertex o = M.vertex dx') with hBX'
    have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm (dx' :: (BX ++ BX')) := by
      refine (List.perm_ext_iff_of_nodup ndBack ?_).mpr fun y => ?_
      · refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨(M.blackDarts_nodup.filter _).filter _,
          (M.blackDarts_nodup.filter _).filter _,fun a ha c hc e => ?_⟩⟩
        · intro h
          rcases List.mem_append.mp h with h | h <;> exact ((memBo dx').mp (List.mem_filter.mp h).1).2.2.2 rfl
        · subst e
          have v₁ : M.vertex a = M.vertex dx := by simpa using (List.mem_filter.mp ha).2
          have v₂ : M.vertex a = M.vertex dx' := by simpa using (List.mem_filter.mp hc).2
          exact vxx' (v₁.symm.trans v₂)
      · rw [back,hm,mergedClass]
        simp only [List.mem_cons,List.mem_append,hBX,hBX',List.mem_filter,decide_eq_true_eq,memBk,memBo]
        constructor
        · rintro ⟨⟨yB,yz,yx⟩,vy⟩
          by_cases yx' : y = dx'
          · exact Or.inl yx'
          · exact Or.inr (vy.imp (fun h => ⟨⟨yB,yz,yx,yx'⟩,h⟩) (fun h => ⟨⟨yB,yz,yx,yx'⟩,h⟩))
        · rintro (rfl | ⟨⟨yB,yz,yx,-⟩,vy⟩ | ⟨⟨yB,yz,yx,-⟩,vy⟩)
          · exact ⟨⟨dx'B,Ne.symm dzx',Ne.symm dxx'⟩,Or.inr rfl⟩
          · exact ⟨⟨yB,yz,yx⟩,Or.inl vy⟩
          · exact ⟨⟨yB,yz,yx⟩,Or.inr vy⟩
    refine List.Perm.trans ?_ (key.map _).symm
    rw [List.map_cons,List.map_append]
    have r₀ : rootAt M hostIn legs root stem fringe d b dx' = legName (M.name dx') := by
      unfold rootAt; exact ite_eq_left_iff.mpr fun h => absurd rfl h
    rw [r₀]
    refine List.Perm.cons _ (List.Perm.append ?_ ?_)
    · -- the darts at `x`
      have rX : ∀ o ∈ BX, rootAt M hostIn legs root stem fringe d b o =
          if stemXA M hostIn stem fringe d b = [] then root o else clearLeg (revChain (chainXA M legs root d b)) (root o) := by
        intro o ho
        obtain ⟨oBo,vo⟩ := List.mem_filter.mp ho
        have vo' : M.vertex o = M.vertex dx := by simpa using vo
        have ox' : o ≠ dx' := ((memBo o).mp oBo).2.2.2
        unfold rootAt
        rw [ite_eq_right_iff.mpr fun h => absurd h ox']
        by_cases hL : stemXA M hostIn stem fringe d b = []
        · have n₁ : ¬(M.vertex o = M.vertex dx ∧ stemXA M hostIn stem fringe d b ≠ []) := fun h => h.2 hL
          have n₂ : ¬(M.vertex o = M.vertex dx' ∧ stem dx' ≠ []) := fun h => vxx' (vo'.symm.trans h.1)
          rw [ite_eq_right_iff.mpr fun h => absurd h n₁,ite_eq_right_iff.mpr fun h => absurd h n₂,
            ite_eq_left_iff.mpr fun h => absurd hL h]
        · rw [ite_eq_left_iff.mpr fun h => absurd ⟨vo',hL⟩ h,ite_eq_right_iff.mpr fun h => absurd h hL]
      rw [List.map_congr_left rX]
      have roots := T.roots_at_vertex M m hostIn legs physical old root stem fringe W dx dxB Bo (fun o =>
        ⟨fun ⟨h,vo⟩ => ⟨((memBo o).mp h).1,vo,((memBo o).mp h).2.2.1⟩,
          fun ⟨oB,vo,ox⟩ => ⟨(memBo o).mpr ⟨oB,fun e => vzx (by rw [← e,vo]),ox,fun e => vxx' (by rw [← e,vo])⟩,vo⟩⟩)
        (M.blackDarts_nodup.filter _)
      unfold clearOthers
      by_cases hL : stemXA M hostIn stem fringe d b = []
      · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
        simp only [hL,↓reduceIte]
        exact roots.symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h hL]
        simp only [hL,↓reduceIte]
        have fst : (chainXA M legs root d b).map (·.1) = (rotateAt (root dx) (legs (M.vertex dx))).tail := clearChain_fst _ _ _ _
        rw [revChain_legs _ (by rw [fst]; exact ndOx),fst]
        simpa [List.map_map,Function.comp_def] using (roots.map (clearLeg (revChain (chainXA M legs root d b)))).symm
    · -- the darts at `x'`
      have rX : ∀ o ∈ BX', rootAt M hostIn legs root stem fringe d b o =
          if stem dx' = [] then root o else clearLeg (revChain (chainX'A M legs root d b)) (root o) := by
        intro o ho
        obtain ⟨oBo,vo⟩ := List.mem_filter.mp ho
        have vo' : M.vertex o = M.vertex dx' := by simpa using vo
        have ox' : o ≠ dx' := ((memBo o).mp oBo).2.2.2
        have n₁ : ¬(M.vertex o = M.vertex dx ∧ stemXA M hostIn stem fringe d b ≠ []) :=
          fun h => vxx' (h.1.symm.trans vo')
        unfold rootAt
        rw [ite_eq_right_iff.mpr fun h => absurd h ox',ite_eq_right_iff.mpr fun h => absurd h n₁]
        by_cases hL : stem dx' = []
        · have n₂ : ¬(M.vertex o = M.vertex dx' ∧ stem dx' ≠ []) := fun h => h.2 hL
          rw [ite_eq_right_iff.mpr fun h => absurd h n₂,ite_eq_left_iff.mpr fun h => absurd hL h]
        · rw [ite_eq_left_iff.mpr fun h => absurd ⟨vo',hL⟩ h,ite_eq_right_iff.mpr fun h => absurd h hL]
      rw [List.map_congr_left rX]
      have roots := T.roots_at_vertex M m hostIn legs physical old root stem fringe W dx' dx'B Bo (fun o =>
        ⟨fun ⟨h,vo⟩ => ⟨((memBo o).mp h).1,vo,((memBo o).mp h).2.2.2⟩,
          fun ⟨oB,vo,ox⟩ => ⟨(memBo o).mpr ⟨oB,fun e => vzx' (by rw [← e,vo]),fun e => vxx' (by rw [← e,vo]),ox⟩,vo⟩⟩)
        (M.blackDarts_nodup.filter _)
      unfold clearOthers
      by_cases hL : stem dx' = []
      · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
        simp only [hL,↓reduceIte]
        exact roots.symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h hL]
        simp only [hL,↓reduceIte]
        have fst : (chainX'A M legs root d b).map (·.1) = (rotateAt (root dx') (legs (M.vertex dx'))).tail := clearChain_fst _ _ _ _
        rw [revChain_legs _ (by rw [fst]; exact ndOx'),fst]
        simpa [List.map_map,Function.comp_def] using (roots.map (clearLeg (revChain (chainX'A M legs root d b)))).symm
  · -- a vertex away from the cut
    have om : ¬(M.vertex (S.getD v 0) = M.vertex (M.pair d) ∨ M.vertex (S.getD v 0) = M.vertex (M.pair (M.rot d))) :=
      fun h => hm (classAt _ h)
    rw [not_or] at om
    have co := classAway _ om.2
    have lA : legsA M hostIn legs root stem fringe d b v = legs (M.vertex (S.getD v 0)) := by
      unfold legsA srcA; rw [ite_eq_right_iff.mpr fun h => absurd h hm]; rw [co]
    rw [lA]
    refine (W.copyLegs _ (col.vertex_mem_reps _ oLt)).trans ?_
    have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm
        (M.blackDarts.filter fun i => M.vertex i = M.vertex (S.getD v 0)) := by
      refine (List.perm_ext_iff_of_nodup ndBack (M.blackDarts_nodup.filter _)).mpr fun y => ?_
      rw [back,co]
      simp only [List.mem_filter,decide_eq_true_eq,memBk]
      constructor
      · rintro ⟨⟨yB,-,-⟩,cy⟩
        by_cases my : M.vertex y = M.vertex (M.pair d) ∨ M.vertex y = M.vertex (M.pair (M.rot d))
        · rw [classAt y my] at cy; exact absurd cy.symm om.1
        · rw [not_or] at my
          rw [classAway y my.2] at cy
          exact ⟨yB,cy⟩
      · rintro ⟨yB,vy⟩
        have my : ¬(M.vertex y = M.vertex (M.pair d) ∨ M.vertex y = M.vertex (M.pair (M.rot d))) := by
          rw [vy]; exact fun h => h.elim om.1 om.2
        rw [not_or] at my
        refine ⟨⟨yB,fun e => oNotZ (by rw [← vy,e]),fun e => by
          rcases (mergedIff y).mpr (Or.inl (by rw [e])) with h | h
          · exact my.1 h
          · exact my.2 h⟩,?_⟩
        rw [classAway y my.2,vy]
    refine List.Perm.trans ?_ (key.map _).symm
    refine List.Perm.of_eq (List.map_congr_left fun o ho => ?_)
    obtain ⟨-,vo⟩ := List.mem_filter.mp ho
    have vo' : M.vertex o = M.vertex (S.getD v 0) := by simpa using vo
    have nm : ¬(M.vertex o = M.vertex dx ∨ M.vertex o = M.vertex dx') := by
      intro h
      rcases (mergedIff o).mpr h with h' | h'
      · exact om.1 (by rw [← vo']; exact h')
      · exact om.2 (by rw [← vo']; exact h')
    rw [not_or] at nm
    have ox' : o ≠ dx' := fun e => nm.2 (by rw [e])
    unfold rootAt
    rw [ite_eq_right_iff.mpr fun h => absurd h ox',ite_eq_right_iff.mpr fun h => absurd h.1 nm.1,
      ite_eq_right_iff.mpr fun h => absurd h.1 nm.2]

end ReplayTable

end SymPlGH.Record.Direct
