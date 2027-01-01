module

public import SymPlGH.Even.Direct.Bigon.BigonNextMaterial

/-!
# The stems and COPY legs after the black bigon move

See Lemma 14.9. After the black bigon move every stem ends at the leg of its corner
(`tag1_ends`): a strip moved by a clearing reads the old leg of the dart it lands on.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The stems after the black bigon move end at the corner legs.** -/
theorem tag1_ends (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∀ k ∈ M'.blackDarts, linkEnd (rootBigon M hostIn legs root stem fringe d b k)
      (stemBigon M hostIn legs root stem fringe d b k) = legName (M'.name k) := by
  intro k hk
  obtain ⟨klt,oB,-,-⟩ := blackBigon_survivor W.coloured bb step hk
  rw [step.name k klt]
  show linkEnd (tag1Root M hostIn legs root stem fringe d b (srcBigon M d k))
    (tag1Stem M hostIn legs root stem fringe d b (srcBigon M d k)) = legName (M.name (srcBigon M d k))
  obtain ⟨nd4,inB,vbx,vay,vde,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨-,-,bxay⟩ := nd
  set o := srcBigon M d k with ho
  have single : ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn r : ℕ),
      linkEnd (clearLeg ts r) ((clearLinks yIn ts).lookup r).toList = r := fun ts yIn r => by
    have := linkEnd_clearPrefix r [] yIn ts
    rwa [List.append_nil] at this
  by_cases h₁ : o = M.rotBefore (M.pair (M.face d))
  · simp only [tag1Root,tag1Stem,h₁,↓reduceIte,single]
    exact W.ends _ bxB
  by_cases h₂ : o = M.rot (M.rot (M.face d))
  · simp only [tag1Root,tag1Stem,h₂,Ne.symm bxay,↓reduceIte,single]
    exact W.ends _ ayB
  by_cases hx : M.vertex o = M.vertex d
  · simp only [tag1Root,tag1Stem,h₁,h₂,hx,↓reduceIte]
    rw [List.append_assoc,List.append_assoc,linkEnd_clearPrefix,linkEnd_clearPrefix,linkEnd_clearPrefix]
    exact W.ends _ oB
  by_cases hy : M.vertex o = M.vertex (M.face d)
  · have hed : M.vertex (M.face d) ≠ M.vertex d := fun h => hx (hy.trans h)
    simp only [tag1Root,tag1Stem,h₁,h₂,hx,hy,hed,↓reduceIte]
    rw [List.append_assoc,List.append_assoc,linkEnd_clearPrefix,linkEnd_clearPrefix,linkEnd_clearPrefix]
    exact W.ends _ oB
  · simp only [tag1Root,tag1Stem,h₁,h₂,hx,hy,↓reduceIte]
    exact W.ends _ oB

/-- **The COPY legs after the black bigon move** are the roots of the corners at each vertex after the cut: at `x` and
`y` the new legs of the closing clearings, elsewhere the old legs. -/
theorem tag1_copyLegs (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (ndAX : (root (M.rotBefore (M.pair (M.face d))) :: (tag1OthersX M legs root d).reverse).Nodup)
    (ndBX : ((tag1RestX M legs root d b).reverse ++
      [linkEnd (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))]).Nodup)
    (ndCX : ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]).Nodup)
    (ndAY : ((tag1OthersY M legs root d).reverse ++ [root (M.rot (M.rot (M.face d)))]).Nodup)
    (ndBY : (linkEnd (root (M.face d)) (stem (M.face d)) :: (tag1RestY M legs root d b).reverse).Nodup)
    (ndCY : ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).Nodup)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    ∀ v ∈ M'.vertexReps, (legsBigon M hostIn legs root stem fringe d b v).Perm
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (rootBigon M hostIn legs root stem fringe d b)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨nd4,inB,vbx,vay,vde,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨-,-,-,-,-,pdw,pew,-⟩ := bb.facts col
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd := nd4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at nd
  obtain ⟨⟨-,dbx,day⟩,⟨ebx,eay⟩,bxay⟩ := nd
  have hBmap := blackBigon_survivors col bb step
  have ndS : (dartCrosswalk M.count (M.bigonErased d)).Nodup := dartCrosswalk_nodup _ _
  -- the black survivors lie in the crosswalk
  have inS : ∀ o ∈ M.blackDarts, o ≠ d → o ≠ M.face d → o ∈ dartCrosswalk M.count (M.bigonErased d) := by
    intro o oB od oe
    obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
    refine mem_dartCrosswalk.mpr ⟨olt,fun h => ?_⟩
    rcases (M.mem_bigonErased d o).mp h with h | h | h | h
    · exact od h
    · exact oe h
    · rw [h,pdw] at ob; cases ob
    · rw [h,pew] at ob; cases ob
  -- the chain facts
  have rootsX := roots_others_perm M legs root (M.vertex d) d (M.rotBefore (M.pair (M.face d)))
    (tag1OthersX M legs root d) (W.copyLegs _ (W.coloured.vertex_mem_reps d ((M.mem_blackDarts d).mp dB).1))
    (tag1_legsPerm M legs root d hrx hry).1 dB bxB rfl vbx dbx
  have rootsY := roots_others_perm M legs root (M.vertex (M.face d)) (M.face d) (M.rot (M.rot (M.face d)))
    (tag1OthersY M legs root d) (W.copyLegs _ (W.coloured.vertex_mem_reps _ ((M.mem_blackDarts _).mp eB).1))
    (tag1_legsPerm M legs root d hrx hry).2 eB ayB rfl vay eay
  have lAX := tag1ChainAX_legs M legs root d b ndAX
  have lBX := tag1ChainBX_legs M legs root stem fringe d b ndBX
  have lAY := tag1ChainAY_legs M legs root d b ndAY
  have lBY := tag1ChainBY_legs M legs root stem d b ndBY
  have lCX := revChain_legs (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0)
    (by rw [clearChain_fst]; exact ndCX)
  have lCY := revChain_legs (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
    (by rw [clearChain_fst]; exact ndCY)
  rw [clearChain_fst] at lCX lCY
  intro v hv
  obtain ⟨vlt,vrep⟩ : v < M'.count ∧ M'.vertex v = v := by simpa [LiveMap.vertexReps,LiveMap.darts] using hv
  have oS : (dartCrosswalk M.count (M.bigonErased d)).getD v 0 ∈ dartCrosswalk M.count (M.bigonErased d) :=
    step.getD_mem v vlt
  set S := dartCrosswalk M.count (M.bigonErased d) with hS
  set c := M.vertex (S.getD v 0) with hc
  -- the darts at `v` after the cut, read back
  have back : ∀ y, y ∈ (M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0) ↔
      (y ∈ M.blackDarts ∧ y ≠ d ∧ y ≠ M.face d) ∧ M.vertex y = c := by
    intro y
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨k,⟨hk,vk⟩,rfl⟩
      obtain ⟨klt,kB,kd,ke⟩ := blackBigon_survivor col bb step hk
      refine ⟨⟨kB,kd,ke⟩,(blackBigon_cut_vertex col col' sh bb step (step.getD_mem k klt) oS).mp ?_⟩
      rw [step.idxOf_getD ndS k klt,step.idxOf_getD ndS v vlt,vk,vrep]
    · rintro ⟨⟨yB,yd,ye⟩,cy⟩
      have yS := inS y yB yd ye
      have yIn : y ∈ M'.blackDarts.map (fun k => S.getD k 0) := by
        rw [hBmap]; exact List.mem_filter.mpr ⟨yB,by simp [yd,ye]⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp yIn
      refine ⟨k,⟨hk,?_⟩,rfl⟩
      have := (blackBigon_cut_vertex col col' sh bb step yS oS).mpr cy
      rw [step.idxOf_getD ndS k (blackBigon_survivor col bb step hk).1,step.idxOf_getD ndS v vlt,vrep] at this
      exact this
  have ndBack : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Nodup := by
    refine List.Nodup.map_on (fun a ha c' hc' e => ?_) (M'.blackDarts_nodup.filter _)
    have al := (blackBigon_survivor col bb step (List.mem_filter.mp ha).1).1
    have cl := (blackBigon_survivor col bb step (List.mem_filter.mp hc').1).1
    rw [← step.idxOf_getD ndS a al,← step.idxOf_getD ndS c' cl,e]
  have target : (M'.blackDarts.filter fun k => M'.vertex k = v).map (rootBigon M hostIn legs root stem fringe d b) =
      ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).map
        (tag1Root M hostIn legs root stem fringe d b) := by
    rw [List.map_map]; rfl
  rw [target]
  set Sx := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex d ∧ i ≠ d ∧ i ≠ M.rotBefore (M.pair (M.face d)))
    with hSx
  set Sy := M.blackDarts.filter fun i => decide (M.vertex i = M.vertex (M.face d) ∧ i ≠ M.face d ∧
    i ≠ M.rot (M.rot (M.face d))) with hSy
  by_cases cx : c = M.vertex d
  · -- the vertex `x`: the new legs of the closing clearing there
    have lV : legsBigon M hostIn legs root stem fringe d b v =
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
          ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map
            (·.2.1) := by
      unfold legsBigon srcBigon; exact ite_eq_left_iff.mpr fun h => absurd cx h
    rw [lV]
    have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm
        (M.rotBefore (M.pair (M.face d)) :: Sx) := by
      refine (List.perm_ext_iff_of_nodup ndBack (List.nodup_cons.mpr ⟨fun h => ?_,M.blackDarts_nodup.filter _⟩)).mpr
        fun y => ?_
      · simp [hSx] at h
      · rw [back,cx]
        simp only [List.mem_cons,hSx,List.mem_filter,decide_eq_true_eq]
        constructor
        · rintro ⟨⟨yB,yd,ye⟩,vy⟩
          by_cases yb : y = M.rotBefore (M.pair (M.face d))
          · exact Or.inl yb
          · exact Or.inr ⟨yB,vy,yd,yb⟩
        · rintro (rfl | ⟨yB,vy,yd,-⟩)
          · exact ⟨⟨bxB,Ne.symm dbx,Ne.symm ebx⟩,vbx⟩
          · exact ⟨⟨yB,yd,fun h => vde (by rw [← vy,h])⟩,vy⟩
    refine List.Perm.trans ?_ (key.map _).symm
    have hbx : tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))) =
        clearLeg (tag1ChainCX M hostIn legs root stem fringe d b) (tag1SideX M legs root stem fringe d b).r := by
      simp only [tag1Root,↓reduceIte]; rfl
    rw [lCX,List.map_append,List.map_singleton,List.map_cons,hbx]
    refine List.perm_append_comm.trans (List.Perm.cons _ ?_)
    · -- the other darts at `x`: their roots, read through the three clearings
      have rX : ∀ o ∈ Sx, tag1Root M hostIn legs root stem fringe d b o =
          clearLeg (tag1ChainCX M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBX M legs root stem fringe d b)
            (clearLeg (tag1ChainAX M legs root d b) (root o))) := by
        intro o ho
        obtain ⟨vo,-,ob⟩ : M.vertex o = M.vertex d ∧ o ≠ d ∧ o ≠ M.rotBefore (M.pair (M.face d)) := by
          simpa using (List.mem_filter.mp ho).2
        have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => vde (by rw [← vo,h,vay])
        simp only [tag1Root,ob,oa,vo,↓reduceIte]
      rw [List.map_congr_left rX]
      have p : (((Sx.map root).map (clearLeg (tag1ChainAX M legs root d b))).map
          (clearLeg (tag1ChainBX M legs root stem fringe d b))).Perm
              (tag1SideX M legs root stem fringe d b).others := by
        rw [← lBX,← lAX]; exact (rootsX.map _).map _
      have e : Sx.map (fun o => clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)
          (clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o)))) =
          (((Sx.map root).map (clearLeg (tag1ChainAX M legs root d b))).map
            (clearLeg (tag1ChainBX M legs root stem fringe d b))).map
                (clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)) := by
        simp only [List.map_map,Function.comp_def]
      rw [e]
      exact (p.map _).symm
  · by_cases cy : c = M.vertex (M.face d)
    · -- the vertex `y`: the new legs of the closing clearing there
      have lV : legsBigon M hostIn legs root stem fringe d b v =
          (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
            ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
        unfold legsBigon srcBigon
        rw [ite_eq_right_iff.mpr fun h => absurd h cx]
        exact ite_eq_left_iff.mpr fun h => absurd cy h
      rw [lV]
      have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm
          (M.rot (M.rot (M.face d)) :: Sy) := by
        refine (List.perm_ext_iff_of_nodup ndBack (List.nodup_cons.mpr ⟨fun h => ?_,M.blackDarts_nodup.filter _⟩)).mpr
          fun y => ?_
        · simp [hSy] at h
        · rw [back,cy]
          simp only [List.mem_cons,hSy,List.mem_filter,decide_eq_true_eq]
          constructor
          · rintro ⟨⟨yB,yd,ye⟩,vy⟩
            by_cases ya : y = M.rot (M.rot (M.face d))
            · exact Or.inl ya
            · exact Or.inr ⟨yB,vy,ye,ya⟩
          · rintro (rfl | ⟨yB,vy,ye,-⟩)
            · exact ⟨⟨ayB,Ne.symm day,Ne.symm eay⟩,vay⟩
            · exact ⟨⟨yB,fun h => vde (by rw [← vy,h]),ye⟩,vy⟩
      refine List.Perm.trans ?_ (key.map _).symm
      have hay : tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) =
          clearLeg (tag1ChainCY M hostIn legs root stem fringe d b) (tag1SideY M legs root stem d b).r := by
        simp only [tag1Root,Ne.symm bxay,↓reduceIte]; rfl
      rw [lCY,List.map_cons,List.map_cons,hay]
      refine List.Perm.cons _ ?_
      have rY : ∀ o ∈ Sy, tag1Root M hostIn legs root stem fringe d b o =
          clearLeg (tag1ChainCY M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBY M legs root stem d b)
            (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
        intro o ho
        obtain ⟨vo,-,oa⟩ : M.vertex o = M.vertex (M.face d) ∧ o ≠ M.face d ∧ o ≠ M.rot (M.rot (M.face d)) := by
          simpa using (List.mem_filter.mp ho).2
        have ox : M.vertex o ≠ M.vertex d := fun h => vde (h.symm.trans vo)
        have ob : o ≠ M.rotBefore (M.pair (M.face d)) := fun h => ox (by rw [h,vbx])
        have hed : M.vertex (M.face d) ≠ M.vertex d := fun h => ox (vo.trans h)
        simp only [tag1Root,ob,oa,ox,vo,hed,↓reduceIte]
      rw [List.map_congr_left rY]
      have p : (((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).map
          (clearLeg (tag1ChainBY M legs root stem d b))).Perm (tag1SideY M legs root stem d b).others := by
        rw [← lBY,← lAY]; exact (rootsY.map _).map _
      have e : Sy.map (fun o => clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)
          (clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o)))) =
          (((Sy.map root).map (clearLeg (tag1ChainAY M legs root d b))).map
            (clearLeg (tag1ChainBY M legs root stem d b))).map
                (clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)) := by
        simp only [List.map_map,Function.comp_def]
      rw [e]
      exact (p.map _).symm
    · -- a vertex away from the move: its COPY node and roots are kept
      have lV : legsBigon M hostIn legs root stem fringe d b v = legs c := by
        unfold legsBigon srcBigon
        rw [ite_eq_right_iff.mpr fun h => absurd h cx,ite_eq_right_iff.mpr fun h => absurd h cy]
      rw [lV]
      have cR : c ∈ M.vertexReps := by
        rw [hc]; exact col.vertex_mem_reps _ (mem_dartCrosswalk.mp oS).1
      have key : ((M'.blackDarts.filter fun k => M'.vertex k = v).map (fun k => S.getD k 0)).Perm
          (M.blackDarts.filter fun i => M.vertex i = c) := by
        refine (List.perm_ext_iff_of_nodup ndBack (M.blackDarts_nodup.filter _)).mpr fun y => ?_
        rw [back]
        simp only [List.mem_filter,decide_eq_true_eq]
        constructor
        · rintro ⟨⟨yB,-,-⟩,vy⟩; exact ⟨yB,vy⟩
        · rintro ⟨yB,vy⟩
          exact ⟨⟨yB,fun h => cx (by rw [← vy,h]),fun h => cy (by rw [← vy,h])⟩,vy⟩
      have rR : ∀ o ∈ M.blackDarts.filter (fun i => M.vertex i = c),
          tag1Root M hostIn legs root stem fringe d b o = root o := by
        intro o ho
        have vo : M.vertex o = c := by simpa using (List.mem_filter.mp ho).2
        have ox : M.vertex o ≠ M.vertex d := fun h => cx (vo.symm.trans h)
        have oy : M.vertex o ≠ M.vertex (M.face d) := fun h => cy (vo.symm.trans h)
        have ob : o ≠ M.rotBefore (M.pair (M.face d)) := fun h => ox (by rw [h,vbx])
        have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => oy (by rw [h,vay])
        simp only [tag1Root,ob,oa,ox,oy,↓reduceIte]
      refine (W.copyLegs c cR).trans ?_
      rw [← List.map_congr_left rR]
      exact (key.map _).symm

end ReplayTable

end SymPlGH.Record.Direct
