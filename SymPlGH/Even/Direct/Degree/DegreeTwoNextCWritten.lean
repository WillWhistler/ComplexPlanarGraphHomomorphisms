module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCNodes
public import SymPlGH.Even.Direct.Degree.DegreeTwoCopyRotC

/-!
# The state after a degree-two move whose neighbour `x'` has degree two

See Section 14. `ReplayTable.tag0WriteC_written`: the drawing written by
`tag0WriteC` writes the live map after the cut. The surviving dart `dx'` carries the corner, the stem and the
COPY legs of `dx` and the fringe leaves of `dx`, `dz` and `dx'`; every other survivor keeps its material; all of
it is renamed by `renameC` (which fixes the material of the other survivors and every fringe leaf but its
incoming host ribbon).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A chain keeps its words when its ribbons keep theirs. -/
theorem ChainWords.of_eqOn {word word' : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x r : ℕ}
    {links : List StripLink} (h : ∀ e ∈ linkLegs r links ++ chainYs links, word' e = word e)
    (cw : ChainWords word oldLetters letterPath x r links) : ChainWords word' oldLetters letterPath x r links := by
  have := ChainWords.renameAll (word' := word') id (fun e he => h e he) cw
  simpa using this

/-- The source of a black dart after the cut is a black dart other than `dz` and `dx'`; its shore is the shore
of the dart, and its leg and host ribbons are renamed to those of the dart. -/
theorem tagC_src {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {k : ℕ} (hk : k ∈ M'.blackDarts) :
    srcC M d k ∈ M.blackDarts ∧ srcC M d k ≠ M.degreeTwoBlack d ∧ srcC M d k ≠ M.face (M.degreeTwoBlack d) ∧
      M'.shore k = M.shore (srcC M d k) ∧
      KeptC M hostIn root stem d (legName (M.name (srcC M d k))) ∧
      KeptC M hostIn root stem d (hostName (M.name (srcC M d k))) ∧
      renameC M hostIn stem d (legName (M.name (srcC M d k))) = legName (M'.name k) ∧
      renameC M hostIn stem d (hostName (M.name (srcC M d k))) = hostName (M'.name k) := by
  have K₀ := keptC_of_written T M m hostIn legs physical old root stem fringe W d z one
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-,vxx',-⟩ := D
  obtain ⟨-,shX',-⟩ := z.shores W.coloured W.shored
  obtain ⟨klt,oB,oz,ox⟩ := tagB_survivor W.coloured z step hk
  have dxz : M.pair (M.rot (M.degreeTwoBlack d)) ≠ M.degreeTwoBlack d := fun e => vzx (by rw [e])
  have dxx : M.pair (M.rot (M.degreeTwoBlack d)) ≠ M.face (M.degreeTwoBlack d) := fun e => vxx' (by rw [e])
  rw [step.shore k klt,step.name k klt]
  unfold srcC physC
  by_cases h' : (dartCrosswalk M.count (M.vertexErased d)).getD k 0 = M.face (M.degreeTwoBlack d)
  · rw [ite_eq_left_iff.mpr fun h => absurd h' h]
    obtain ⟨kl,kh,-⟩ := K₀.2.2 _ dxB dxz dxx
    refine ⟨dxB,dxz,dxx,by rw [h',shX'],kl,kh,?_,?_⟩
    · rw [kl.rename,swapC_leg,h']
    · rw [kh.rename,swapC_host,h']
  · rw [ite_eq_right_iff.mpr fun h => absurd h h']
    obtain ⟨kl,kh,fx⟩ := K₀.2.2 _ oB oz h'
    exact ⟨oB,oz,h',rfl,kl,kh,(fx ox).1,(fx ox).2⟩

/-- Every fringe leaf after the move is a fringe leaf before it, renamed at the host ribbon it reads. -/
theorem tagC_fringeSrc {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, ∀ f ∈ fringeC M hostIn stem fringe d k,
      ∃ j ∈ M.blackDarts, ∃ g ∈ fringe j, f = { g with hostIn := renameC M hostIn stem d g.hostIn } := by
  have K₀ := keptC_of_written T M m hostIn legs physical old root stem fringe W d z one
  have leafFix : ∀ j ∈ M.blackDarts, ∀ g ∈ fringe j,
      g.renameAll (renameC M hostIn stem d) = { g with hostIn := renameC M hostIn stem d g.hostIn } :=
    fun j hj g hg => FringeLeaf.renameAll_eq_hostIn _ g fun e he => (K₀.1 j hj g hg e he).2
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-⟩ := D
  intro k hk f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have oB := (tagB_survivor W.coloured z step hk).2.1
  split_ifs at hg with hc
  · rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact ⟨_,dxB,g,hg,leafFix _ dxB g hg⟩
      · exact ⟨_,dzB,g,hg,leafFix _ dzB g hg⟩
    · exact ⟨_,dx'B,g,hg,leafFix _ dx'B g hg⟩
  · exact ⟨_,oB,g,hg,leafFix _ oB g hg⟩

/-- The classes of `dx` and `dx'` after the cut are the merged vertex. -/
theorem tagC_classMerged {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    M.cutClass d (M.pair (M.rot (M.degreeTwoBlack d))) = M.vertex (M.pair d) ∧
      M.cutClass d (M.face (M.degreeTwoBlack d)) = M.vertex (M.pair d) := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,-,-,-,-,-,-,vface,-,-,-,mates⟩ := D
  obtain ⟨-,-,vab,-,-⟩ := z.mates col
  have classAt : ∀ t, M.vertex t = M.vertex (M.pair d) ∨ M.vertex t = M.vertex (M.pair (M.rot d)) →
      M.cutClass d t = M.vertex (M.pair d) := by
    intro t ht
    unfold cutClass
    rcases ht with h | h
    · rw [h]; simp [vab]
    · exact ite_eq_left_iff.mpr (fun hn => absurd h hn)
  rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
  · exact ⟨classAt _ (Or.inr (by rw [e₂])),classAt _ (Or.inl (by rw [vface,e₁]))⟩
  · exact ⟨classAt _ (Or.inl (by rw [e₂])),classAt _ (Or.inr (by rw [vface,e₁]))⟩

/-- The COPY legs after the move are the roots of the corners at each vertex after the cut. -/
theorem tag0WriteC_copyLegs {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ v ∈ M'.vertexReps, (legsC M hostIn legs stem d v).Perm ((M'.blackDarts.filter fun k => M'.vertex k = v).map
      fun k => rootC M hostIn root stem d k) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',-,vface,vdz,-,-,mates⟩ := D
  have onlyX' := tagB_onlyX col legs root W.copyLegs dx'B one
  obtain ⟨-,-,vab,-,-⟩ := z.mates col
  obtain ⟨cmX,cmX'⟩ := tagC_classMerged col z
  have hBmap := tagB_survivors col z step
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by
    intro o; simp [hBk]
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  have dx'Bk : dx' ∈ Bk := (memBk dx').mpr ⟨dx'B,Ne.symm dzx',Ne.symm dxx'⟩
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
  have physDx' : physC M d dx' = dx := by unfold physC; exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have physNe : ∀ o, o ≠ dx' → physC M d o = o := fun o h => by
    unfold physC; exact ite_eq_right_iff.mpr fun h' => absurd h' h
  intro v hv
  obtain ⟨vlt,vrep⟩ : v < M'.count ∧ M'.vertex v = v := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv
  have oS : S.getD v 0 ∈ S := step.getD_mem v vlt
  have oNotZ : M.vertex (S.getD v 0) ≠ M.vertex dz := by rw [vdz]; exact survivor_vertex col z oS
  have oLt : S.getD v 0 < M.count := (mem_dartCrosswalk.mp oS).1
  -- the vertex of the kept COPY node
  obtain ⟨c₀,hc₀,c₀rep,memIff⟩ : ∃ c₀, legsC M hostIn legs stem d v = (legs c₀).map (renameC M hostIn stem d) ∧
      c₀ ∈ M.vertexReps ∧ ∀ y, (∃ x, (x ∈ Bk ∧ M.cutClass d x = M.cutClass d (S.getD v 0)) ∧ physC M d x = y) ↔
        (y ∈ M.blackDarts ∧ M.vertex y = c₀) := by
    unfold legsC
    by_cases hm : M.cutClass d (S.getD v 0) = M.vertex (M.pair d)
    · refine ⟨M.vertex dx,by rw [ite_eq_left_iff.mpr fun h => absurd hm h],
        col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dxB).1,fun y => ⟨?_,?_⟩⟩
      · rintro ⟨x,⟨hx,cx⟩,rfl⟩
        obtain ⟨xB,xz,xx⟩ := (memBk x).mp hx
        by_cases xd : x = dx'
        · rw [xd,physDx']; exact ⟨dxB,rfl⟩
        · rw [physNe x xd]
          rw [hm] at cx
          have mx : M.vertex x = M.vertex (M.pair d) ∨ M.vertex x = M.vertex (M.pair (M.rot d)) := by
            by_contra n
            rw [not_or] at n
            rw [classAway x n.2] at cx
            exact n.1 cx
          rcases (mergedIff x).mp mx with v' | v'
          · exact ⟨xB,v'⟩
          · exact absurd (onlyX' x xB v') xd
      · rintro ⟨yB,vy⟩
        by_cases yd : y = dx
        · exact ⟨dx',⟨dx'Bk,by rw [hm,cmX']⟩,by rw [yd,physDx']⟩
        · have yd' : y ≠ dx' := fun e => vxx' (by rw [← vy,e])
          refine ⟨y,⟨(memBk y).mpr ⟨yB,fun e => vzx (by rw [← e,vy]),yd⟩,?_⟩,physNe y yd'⟩
          rw [hm]
          exact classAt y ((mergedIff y).mpr (Or.inl vy))
    · have om : ¬(M.vertex (S.getD v 0) = M.vertex (M.pair d) ∨
          M.vertex (S.getD v 0) = M.vertex (M.pair (M.rot d))) := fun h => hm (classAt _ h)
      rw [not_or] at om
      have co := classAway _ om.2
      refine ⟨M.vertex (S.getD v 0),by rw [ite_eq_right_iff.mpr (fun h => absurd h hm),co],
        col.vertex_mem_reps _ oLt,fun y => ⟨?_,?_⟩⟩
      · rintro ⟨x,⟨hx,cx⟩,rfl⟩
        obtain ⟨xB,-,-⟩ := (memBk x).mp hx
        rw [co] at cx
        by_cases mx : M.vertex x = M.vertex (M.pair d) ∨ M.vertex x = M.vertex (M.pair (M.rot d))
        · rw [classAt x mx] at cx; exact absurd cx.symm om.1
        · have xd : x ≠ dx' := fun e => mx ((mergedIff x).mpr (Or.inr (by rw [e])))
          rw [not_or] at mx
          rw [classAway x mx.2] at cx
          rw [physNe x xd]
          exact ⟨xB,cx⟩
      · rintro ⟨yB,vy⟩
        have my : ¬(M.vertex y = M.vertex (M.pair d) ∨ M.vertex y = M.vertex (M.pair (M.rot d))) := by
          rw [vy]; exact fun h => h.elim om.1 om.2
        have yd' : y ≠ dx' := fun e => my ((mergedIff y).mpr (Or.inr (by rw [e])))
        rw [not_or] at my
        refine ⟨y,⟨(memBk y).mpr ⟨yB,fun e => oNotZ (by rw [← vy,e]),fun e => by
          rcases (mergedIff y).mpr (Or.inl (by rw [e])) with h | h
          · exact my.1 h
          · exact my.2 h⟩,?_⟩,physNe y yd'⟩
        rw [classAway y my.2,co,vy]
  rw [hc₀]
  refine ((W.copyLegs c₀ c₀rep).map _).trans ?_
  have physInj : ∀ a ∈ Bk, ∀ b ∈ Bk, physC M d a = physC M d b → a = b := by
    intro a ha b hb e
    have adx := ((memBk a).mp ha).2.2
    have bdx := ((memBk b).mp hb).2.2
    by_cases ad : a = dx' <;> by_cases bd : b = dx'
    · rw [ad,bd]
    · rw [ad,physDx',physNe b bd] at e; exact absurd e.symm bdx
    · rw [bd,physDx',physNe a ad] at e; exact absurd e adx
    · rwa [physNe a ad,physNe b bd] at e
  have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map fun k => physC M d (S.getD k 0)).Perm
      (M.blackDarts.filter fun i => M.vertex i = c₀) := by
    refine (List.perm_ext_iff_of_nodup ?_ (M.blackDarts_nodup.filter _)).mpr fun y => ?_
    · refine List.Nodup.map_on (fun a ha b hb e => ?_) (M'.blackDarts_nodup.filter _)
      have al := kInfo a (List.mem_filter.mp ha).1
      have bl := kInfo b (List.mem_filter.mp hb).1
      have := physInj _ al.2 _ bl.2 e
      rw [← step.idxOf_getD nd a al.1,← step.idxOf_getD nd b bl.1,this]
    · simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
      refine Iff.trans ?_ (memIff y)
      constructor
      · rintro ⟨k,⟨hk,vk⟩,rfl⟩
        refine ⟨S.getD k 0,⟨(kInfo k hk).2,(cut_vertex col col' z step (BkS _ (kInfo k hk).2) oS).mp ?_⟩,rfl⟩
        rw [step.idxOf_getD nd k (kInfo k hk).1,step.idxOf_getD nd v vlt,vk,vrep]
      · rintro ⟨x,⟨hx,cx⟩,rfl⟩
        have xS := BkS x hx
        refine ⟨S.idxOf x,⟨?_,?_⟩,by rw [idxBack x xS]⟩
        · rw [← hBmap] at hx
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
          rw [step.idxOf_getD nd k (kInfo k hk).1]; exact hk
        · have := (cut_vertex col col' z step xS oS).mpr cx
          rw [step.idxOf_getD nd v vlt,vrep] at this
          exact this
  have := key.map (fun o => renameC M hostIn stem d (root o))
  rw [List.map_map] at this
  rw [List.map_map]
  exact this.symm

/-- The host paths after the move: the survivor `dx'` runs from the host ribbon of `dx'` (formerly that of `dx`)
through the fringe leaves of `dx`, `dz` and `dx'`; every other survivor keeps its host path; each ends at the
renamed host ribbon read by the next corner after the cut. -/
theorem tag0WriteC_paths {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, HostPath (hostName (M'.name k)) (fringeC M hostIn stem fringe d k)
      (hostInC M hostIn stem d (M'.face k)) := by
  have col := W.coloured
  have K₀ := keptC_of_written T M m hostIn legs physical old root stem fringe W d z one
  obtain ⟨sZ,-,-,-,-,-,-,-,sCx',-,fixedZ'⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  have D := tagB_darts col z
  dsimp only at D sZ sCx' fixedZ'
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',facedx,-,-,-,whiteMate,mates⟩ := D
  obtain ⟨-,-,-,-,-,-,-,dx'out,dx'lt⟩ := z.facts col
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set ρ := renameC M hostIn stem d with hρ
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  have dxlt := ((M.mem_blackDarts _).mp dxB).1
  have dzlt := ((M.mem_blackDarts _).mp dzB).1
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  have dzx : dz ≠ dx := fun e => vzx (by rw [e])
  have ρfixLeaf : ∀ j ∈ M.blackDarts, ∀ g ∈ fringe j, ∀ e ∈ leafRibbons g, ρ e = e := fun j hj g hg e he =>
    (K₀.1 j hj g hg e he).2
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
  have inZz : hostIn dz ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro h
    rcases pairsMem dz _ h with h | h
    · exact (List.nodup_cons.mp sZ).1 (by rw [h]; exact List.mem_cons_self)
    · exact (List.nodup_cons.mp sZ).1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have inXx : hostIn dx' ∉ (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')).map Prod.snd := by
    intro h
    rcases pairsMem dx' _ h with h | h
    · exact (List.nodup_cons.mp sCx').1 (by rw [h]; exact List.mem_cons_self)
    · exact (List.nodup_cons.mp sCx').1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have eZ : ρ (hostIn dz) = ρ (hostName (M.name dz)) := by
    show swapC M d (mergeRename _ (mergeRename _ (hostIn dz))) =
      swapC M d (mergeRename _ (mergeRename _ (hostName (M.name dz))))
    have hz : mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) (hostName (M.name dz)) =
        hostIn dz := mergeRename_head _ _ _
    rw [mergeRename_off_snd _ _ (fixedZ' _ List.mem_cons_self).2,
      mergeRename_off_snd _ _ (fixedZ' _ (List.mem_cons_of_mem _ List.mem_cons_self)).2,
      mergeRename_off_snd _ _ inZz,hz]
  have eX : ρ (hostIn dx') = ρ (hostName (M.name dx')) := by
    show swapC M d (mergeRename _ (mergeRename _ (hostIn dx'))) =
      swapC M d (mergeRename _ (mergeRename _ (hostName (M.name dx'))))
    have hx : mergeRename (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')) (hostName (M.name dx')) =
        hostIn dx' := mergeRename_head _ _ _
    rw [mergeRename_off_snd _ _ inXx,hx]
  have physDx' : physC M d dx' = dx := by unfold physC; exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have physNe : ∀ o, o ≠ dx' → physC M d o = o := fun o h => by
    unfold physC; exact ite_eq_right_iff.mpr fun h' => absurd h' h
  have dx'S := tagB_inCrosswalk col z dx'B (Ne.symm dzx') (Ne.symm dxx')
  -- a black face successor other than `dx` survives and is read on itself
  have away : ∀ o ∈ M.blackDarts, o ≠ dz → o ≠ dx → M.face o ≠ dx →
      M.face o ∈ S ∧ M.face o ≠ dx' ∧ M.face o ≠ M.pair d ∧ M.face o ≠ M.pair (M.rot d) := by
    intro o oB oz ox hc
    have olt := ((M.mem_blackDarts o).mp oB).1
    have fB : M.face o ∈ M.blackDarts :=
      (M.mem_blackDarts _).mpr ⟨col.rotLt _ (col.pairLt _ olt),by
        rw [col.blackFace _ olt]; exact ((M.mem_blackDarts _).mp oB).2⟩
    have fz : M.face o ≠ dz := fun e => ox (faceInj _ _ olt dxlt (by rw [e,facedx]))
    have notWhite : M.face o ≠ M.pair dz := fun e => by
      have := ((M.mem_blackDarts _).mp fB).2; rw [e,whiteMate] at this; cases this
    refine ⟨tagB_inCrosswalk col z fB fz hc,fun e => oz (faceInj _ _ olt dzlt e),?_,?_⟩
    · rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [← e₁]; exact notWhite
      · rw [← e₂]; exact hc
    · rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [← e₂]; exact hc
      · rw [← e₁]; exact notWhite
  intro k hk
  obtain ⟨klt,oB,oz,ox⟩ := tagB_survivor col z step hk
  have oS := tagB_inCrosswalk col z oB oz ox
  have olt := (mem_dartCrosswalk.mp oS).1
  have kidx : S.idxOf (S.getD k 0) = k := step.idxOf_getD nd k klt
  obtain ⟨-,-,-,-,-,-,-,hname⟩ := tagC_src T M M' m hostIn legs physical old root stem fringe W d z one step hk
  unfold fringeC hostInC
  by_cases h' : S.getD k 0 = dx'
  · have src : srcC M d k = dx := by unfold srcC; rw [h',physDx']
    have kk : S.idxOf dx' = k := by rw [← h']; exact kidx
    rw [src] at hname
    rw [← hname]
    rw [ite_eq_left_iff.mpr (fun h => absurd h' h),List.map_append,List.map_append]
    have p₁ := hostPath_hostIn ρ _ _ _ (W.paths dx dxB) (ρfixLeaf dx dxB)
    have p₂ := hostPath_hostIn ρ _ _ _ (W.paths dz dzB) (ρfixLeaf dz dzB)
    have p₃ := hostPath_hostIn ρ _ _ _ (W.paths dx' dx'B) (ρfixLeaf dx' dx'B)
    rw [facedx,eZ] at p₁
    rw [eX] at p₂
    have path := hostPath_append _ _ _ _ _ (hostPath_append _ _ _ _ _ p₁ p₂) p₃
    convert path using 2
    by_cases hf : M.face dx' = dx
    · have fa := LiveMap.DegreeTwoAt.face_after col z step dx' dx'lt dx'out hf
      rw [kk] at fa
      rw [fa,src,hf]
    · obtain ⟨fS,fx',fa,fb⟩ := away dx' dx'B (Ne.symm dzx') (Ne.symm dxx') hf
      have cf := cut_face col z step dx'S fa fb
      rw [kk] at cf
      rw [cf]
      unfold srcC
      rw [getD_idxOf fS,physNe _ fx']
  · have src : srcC M d k = S.getD k 0 := by unfold srcC; rw [physNe _ h']
    rw [src] at hname
    rw [ite_eq_right_iff.mpr (fun h => absurd h h')]
    have p₁ := hostPath_hostIn ρ _ _ _ (W.paths _ oB) (ρfixLeaf _ oB)
    have e1 : ρ (hostName (M.name ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))) =
        hostName (M'.name k) := hname
    rw [e1] at p₁
    convert p₁ using 2
    by_cases hc : M.face (S.getD k 0) = dx
    · have fa := LiveMap.DegreeTwoAt.face_after col z step _ olt (mem_dartCrosswalk.mp oS).2 hc
      rw [kidx] at fa
      rw [fa]
      unfold srcC
      rw [getD_idxOf dx'S,physDx',hc]
    · obtain ⟨fS,fx',fa,fb⟩ := away _ oB oz ox hc
      have cf := cut_face col z step oS fa fb
      rw [kidx] at cf
      rw [cf]
      unfold srcC
      rw [getD_idxOf fS,physNe _ fx']

/-- The old ribbons of the fringe leaves after the move are distinct. -/
theorem tag0WriteC_leafOlds {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.blackDarts.flatMap fun i =>
      (fringeC M hostIn stem fringe d i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup := by
  have col := W.coloured
  have K₀ := keptC_of_written T M m hostIn legs physical old root stem fringe W d z one
  have leafFix : ∀ j ∈ M.blackDarts, ∀ g ∈ fringe j,
      g.renameAll (renameC M hostIn stem d) = { g with hostIn := renameC M hostIn stem d g.hostIn } :=
    fun j hj g hg => FringeLeaf.renameAll_eq_hostIn _ g fun e he => (K₀.1 j hj g hg e he).2
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',-⟩ := D
  have hBmap := tagB_survivors col z step
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx']) with hBo
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by
    intro o; simp [hBk]
  have dzx : dz ≠ dx := fun e => vzx (by rw [e])
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  have inner : ∀ k ∈ M'.blackDarts, (fringeC M hostIn stem fringe d k).flatMap
      (fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]) =
      (fringeSrcC M fringe d (S.getD k 0)).flatMap leafOld := by
    intro k hk
    have oB := (tagB_survivor col z step hk).2.1
    unfold fringeC fringeSrcC
    rw [List.flatMap_map]
    split_ifs
    · refine List.flatMap_congr fun g hg => ?_
      obtain ⟨j,hj,hgj⟩ : ∃ j ∈ M.blackDarts, g ∈ fringe j := by
        simp only [List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · exact ⟨dx,dxB,hg⟩
        · exact ⟨dz,dzB,hg⟩
        · exact ⟨dx',dx'B,hg⟩
      rw [leafFix j hj g hgj]; rfl
    · exact List.flatMap_congr fun g hg => by rw [leafFix _ oB g hg]; rfl
  rw [List.flatMap_congr inner]
  have e₁ : (M'.blackDarts.flatMap fun k => (fringeSrcC M fringe d (S.getD k 0)).flatMap leafOld) =
      Bk.flatMap fun o => (fringeSrcC M fringe d o).flatMap leafOld := by
    rw [← hBmap,List.flatMap_map]
  rw [e₁]
  have BkPerm : Bk.Perm (dx' :: Bo) := by
    have sp := perm_split Bk [dx'] (M.blackDarts_nodup.filter _) (List.nodup_singleton _) (by
      intro i hi; rw [List.mem_singleton.mp hi]; exact (memBk dx').mpr ⟨dx'B,Ne.symm dzx',Ne.symm dxx'⟩)
    have e : (Bk.filter fun x => decide (x ∉ [dx'])) = Bo := by
      rw [hBk,hBo,List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases a : i = dz <;> by_cases b : i = dx <;> by_cases c : i = dx' <;> simp [a,b,c]
    rw [e] at sp
    exact sp
  have fsD : fringeSrcC M fringe d dx' = fringe dx ++ fringe dz ++ fringe dx' := by
    unfold fringeSrcC; exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have fsO : ∀ o ∈ Bo, fringeSrcC M fringe d o = fringe o := fun o ho => by
    have : o ≠ dx' := by simp [hBo] at ho; exact ho.2.2.2
    unfold fringeSrcC; exact ite_eq_right_iff.mpr fun h => absurd h this
  have permB : M.blackDarts.Perm ([dz,dx,dx'] ++ Bo) :=
    perm_split M.blackDarts [dz,dx,dx'] M.blackDarts_nodup (by simp [dzx,dzx',dxx']) (by
      intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl <;> assumption)
  have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
  refine (List.Perm.nodup_iff ?_).mp big
  refine (permB.flatMap_right _).trans ?_
  refine List.Perm.trans ?_ (BkPerm.flatMap_right _).symm
  rw [List.flatMap_cons,fsD,show (Bo.flatMap fun o => (fringeSrcC M fringe d o).flatMap leafOld) =
    Bo.flatMap fun o => (fringe o).flatMap leafOld from List.flatMap_congr fun o ho => by rw [fsO o ho]]
  rw [List.perm_iff_count]; intro y
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append]
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after a degree-two move whose neighbour `x'` has degree two** (Section 14): the drawing
written by `tag0WriteC` writes the live map after the cut. The survivor `dx'` carries the corner, the stem and
the COPY legs of `dx` and the fringe leaves of `dx`, `dz` and `dx'`; every other survivor keeps its material;
everything is renamed by the two contractions and the exchange of the names of `dx` and `dx'`. -/
theorem tag0WriteC_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag0WriteC M hostIn root stem d m) (hostInC M hostIn stem d) (legsC M hostIn legs stem d)
      (physicalC T M M' hostIn root stem fringe d) (old.map (renameNode (renameC M hostIn stem d)))
      (rootC M hostIn root stem d) (stemC M hostIn stem d) (fringeC M hostIn stem fringe d) := by
  have col := W.coloured
  have K₀ := keptC_of_written T M m hostIn legs physical old root stem fringe W d z one
  have src := tagC_fringeSrc T M M' m hostIn legs physical old root stem fringe W d z one step
  have sv := fun k (hk : k ∈ M'.blackDarts) => tagC_src T M M' m hostIn legs physical old root stem fringe W d z one step hk
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  set ρ := renameC M hostIn stem d with hρ
  have fixW : ∀ j ∈ M.blackDarts, ∀ g ∈ fringe j, ∀ e ∈ leafRibbons g,
      macroWord (T.tag0WriteC M hostIn root stem d m) e = macroWord m e := fun j hj g hg e he => by
    have h := K₀.1 j hj g hg e he
    calc macroWord (T.tag0WriteC M hostIn root stem d m) e
        = macroWord (T.tag0WriteC M hostIn root stem d m) (ρ e) := by rw [h.2]
      _ = macroWord m e := h.1.word T m W.wf
  have keptY : ∀ k ∈ M'.blackDarts, ∀ e ∈ chainYs (stem (srcC M d k)), KeptC M hostIn root stem d e := fun k hk e he =>
    (K₀.2.1 _ (sv k hk).1 (sv k hk).2.1 (sv k hk).2.2.1 e (List.mem_append_right _ he)).1
  have classSrc : ∀ k ∈ M'.blackDarts, M.cutClass d (srcC M d k) =
      M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) := by
    intro k _
    unfold srcC physC
    split_ifs with h
    · rw [h,(tagC_classMerged col z).1,(tagC_classMerged col z).2]
    · rfl
  refine { wf := (T.tag0WriteC_value M m hostIn legs physical old root stem fringe W d z one).2
           coloured := col'
           shored := sh'
           nodes := tag0WriteC_nodes T M M' m hostIn legs physical old root stem fringe W d z one col' step
           phys := List.Perm.refl _
           ends := ?_
           copyLegs := tag0WriteC_copyLegs T M M' m hostIn legs physical old root stem fringe W d z one col' step
           copy_rot := tag0WriteC_copyRot col col' z step W.copy_rot hostIn stem one
           paths := tag0WriteC_paths T M M' m hostIn legs physical old root stem fringe W d z one step
           chains := ?_
           leaves := ?_
           hostWord := ?_
           hostOutWord := ?_
           stemOld := ?_
           stemYs := ?_
           stemsApart := ?_
           leafOlds := tag0WriteC_leafOlds T M M' m hostIn legs physical old root stem fringe W d z one step }
  · intro k hk
    obtain ⟨sB,-,-,-,-,-,hl,-⟩ := sv k hk
    unfold rootC stemC
    rw [linkEnd_renameAll,W.ends _ sB]
    exact hl
  · intro k hk
    obtain ⟨sB,sz,sx',sh,-⟩ := sv k hk
    show ChainWords _ _ _ (T.L.strand (M'.shore k)) _ _
    rw [sh]
    exact KeptC.chain T m W.wf _ _ _ (fun e he => (K₀.2.1 _ sB sz sx' e he).1) (W.chains _ sB)
  · intro k hk f hf
    obtain ⟨j,hj,g,hg,rfl⟩ := src k hk f hf
    obtain ⟨l1,l2,l3,l4,l5⟩ := W.leaves j hj g hg
    have inp : g.input ∈ leafRibbons g := by simp [leafRibbons]
    refine ⟨l1,l2,ChainWords.of_eqOn (fun e he => fixW j hj g hg e (by
      simp only [leafRibbons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) l3,?_,?_⟩
    · show ∀ a ∈ macroWord _ g.input, _
      rw [fixW j hj g hg _ inp]; exact l4
    · show PathChain _ _ (macroWord _ g.input)
      rw [fixW j hj g hg _ inp]; exact l5
  · intro k hk
    obtain ⟨sB,-,-,-,-,kh,-,hh⟩ := sv k hk
    rw [← hh,kh.word T m W.wf]
    exact W.hostWord _ sB
  · intro k hk f hf
    obtain ⟨j,hj,g,hg,rfl⟩ := src k hk f hf
    show macroWord _ g.hostOut = _
    rw [fixW j hj g hg _ (by simp [leafRibbons])]
    exact W.hostOutWord j hj g hg
  · intro i hi j hj f hf y hy hy'
    obtain ⟨j',hj',g,hg,rfl⟩ := src j hj f hf
    change y ∈ chainYs (stemC M hostIn stem d i) at hy
    unfold stemC at hy
    rw [chainYs_renameAll] at hy
    obtain ⟨y₀,hy₀,rfl⟩ := List.mem_map.mp hy
    change ρ y₀ ∈ leafOld g at hy'
    have er := K₀.1 j' hj' g hg _ (leafOld_mem_ribbons g _ hy')
    have := (keptY i hi y₀ hy₀).inj er.1 er.2.symm
    rw [← this] at hy'
    exact W.stemOld _ (sv i hi).1 j' hj' g hg y₀ hy₀ hy'
  · intro k hk
    change (chainYs (stemC M hostIn stem d k)).Nodup
    unfold stemC
    rw [chainYs_renameAll]
    exact (W.stemYs _ (sv k hk).1).map_on fun a ha b hb e => (keptY k hk a ha).inj (keptY k hk b hb) e
  · intro i hi j hj vne y hy hy'
    change y ∈ chainYs (stemC M hostIn stem d i) at hy
    change y ∈ chainYs (stemC M hostIn stem d j) at hy'
    unfold stemC at hy hy'
    rw [chainYs_renameAll] at hy hy'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    obtain ⟨b,hb,e⟩ := List.mem_map.mp hy'
    have ab := (keptY j hj b hb).inj (keptY i hi a ha) e
    obtain ⟨il,-⟩ := tagB_survivor col z step hi
    obtain ⟨jl,-⟩ := tagB_survivor col z step hj
    refine W.stemsApart _ (sv i hi).1 _ (sv j hj).1 (fun v => vne ?_) a ha (ab ▸ hb)
    have c : M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD i 0) =
        M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD j 0) := by
      rw [← classSrc i hi,← classSrc j hj]; unfold cutClass; rw [v]
    have := (cut_vertex col col' z step (step.getD_mem i il) (step.getD_mem j jl)).mpr c
    rwa [step.idxOf_getD nd i il,step.idxOf_getD nd j jl] at this

end ReplayTable

end SymPlGH.Record.Direct
