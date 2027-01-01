module

public import SymPlGH.Even.Direct.Bigon.BigonNextWritten
public import SymPlGH.Even.Direct.CopyRotCut

/-!
# The COPY legs after the black bigon move follow the rotation

See Section 14. The cut of a black bigon erases the dart `d` at `x` and
the dart `e = face d` at `y`; at a black survivor the second rotation target after the cut is the second rotation
before it, an erased dart passed over (`blackBigon_cut_rot2`). The black bigon move writes at `x` the new legs of the
clearing that closes the face: read from the dart after `d`, they end at the bare corner `bx`; at `y` they run from
the bare corner `ay`, the dart after `e`, to the dart before `e`. Each new leg is the old leg of its dart read
through the three clearings at the vertex (`tag1ChainAX_legs`, `tag1ChainBX_legs`, `revChain_legs`). So the COPY
legs after the move are the roots after the move of the surviving black darts, in the order of the rotation after the
cut (`tag1_copyRot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The second rotation after the cut of a black bigon** (Lemma 14.9): at a black dart `o` the second rotation target
after the cut is `rot (rot o)`, the erased darts `d` and `face d` passed over. -/
theorem blackBigon_cut_rot2 {M : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.BlackBigonAt d) {o : ℕ}
    (olt : o < M.count) (bo : M.black o = true) :
    M.bigonSplice d (M.rot (M.bigonSplice d (M.rot o))) =
      if M.rot (M.rot o) = d then M.rot (M.rot d)
      else if M.rot (M.rot o) = M.face d then M.rot (M.rot (M.face d)) else M.rot (M.rot o) := by
  obtain ⟨elt,eb,-,pd,pe,pdw,pew,rpe,rpd,ed⟩ := b.facts col
  have rlt : M.rot o < M.count := col.rotLt o olt
  -- a black dart is left by the splice
  have keep : ∀ t, M.black t = true → M.bigonSplice d t = t := fun t bt =>
    M.bigonSplice_of_ne d t (fun h => by rw [h,pdw] at bt; cases bt) (fun h => by rw [h,pew] at bt; cases bt)
  have black2 : ∀ t, t < M.count → M.black t = true → M.black (M.rot (M.rot t)) = true := fun t ht bt => by
    rw [col.black_rot _ (col.rotLt t ht),col.black_rot t ht,bt]; rfl
  by_cases h₁ : M.rot o = M.pair d
  · -- the dart before `pair d`: its second rotation is `face d`
    have s : M.bigonSplice d (M.rot o) = M.rot (M.face d) := by
      rw [h₁]
      simp only [LiveMap.bigonSplice,↓reduceIte]
      show M.rot (M.pair (M.pair (M.face d))) = M.rot (M.face d)
      rw [col.pairPair _ elt]
    have r2 : M.rot (M.rot o) = M.face d := by rw [h₁]; exact rpd
    rw [s,keep _ (black2 _ elt eb),r2,ite_eq_right ed,ite_eq_left rfl]
  · by_cases h₂ : M.rot o = M.pair (M.face d)
    · -- the dart before `pair (face d)`: its second rotation is `d`
      have ne : M.pair (M.face d) ≠ M.pair d := fun h => ed (col.pair_inj _ elt _ b.lt h)
      have s : M.bigonSplice d (M.rot o) = M.rot d := by
        rw [h₂]
        simp only [LiveMap.bigonSplice,ne,↓reduceIte]
        show M.rot (M.pair (M.pair d)) = M.rot d
        rw [col.pairPair _ b.lt]
      have r2 : M.rot (M.rot o) = d := by rw [h₂]; exact rpe
      rw [s,keep _ (black2 _ b.lt b.black),r2,ite_eq_left rfl]
    · have nd : M.rot (M.rot o) ≠ d := fun h => h₂ (col.rotInj _ rlt _ pe (h.trans rpe.symm))
      have ne : M.rot (M.rot o) ≠ M.face d := fun h => h₁ (col.rotInj _ rlt _ pd (h.trans rpd.symm))
      rw [M.bigonSplice_of_ne d _ h₁ h₂,keep _ (black2 _ olt bo),ite_eq_right nd,ite_eq_right ne]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The COPY legs after the black bigon move follow the rotation** (Section 14): at `x` the new legs of the
clearing that closes the face are the roots after the move of the darts after `d`, ending at the bare corner `bx`; at
`y` they are those of the bare corner `ay` and the darts after it, ending at the dart before `e`; elsewhere they are the
old legs; each list follows the rotation after the cut. -/
theorem tag1_copyRot (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    M'.CopyRot (legsBigon M hostIn legs root stem fringe d b) (rootBigon M hostIn legs root stem fringe d b) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨nd4,inB,vbx,vay,vde,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  obtain ⟨elt,-,-,-,-,pdw,pew,rpe,-,-⟩ := bb.facts col
  obtain ⟨-,rbx,-,-,-,-,-,-,-,-⟩ := bb.others col sh
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nd' := nd4
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at nd'
  obtain ⟨⟨-,dbx,-⟩,⟨-,eay⟩,bxay⟩ := nd'
  have surv := blackBigon_blackSurvivors col bb
  have nd : (dartCrosswalk M.count (M.bigonErased d)).Nodup := dartCrosswalk_nodup _ _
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
  -- the black survivors at a vertex
  have target : ∀ V i, i ∈ ((dartCrosswalk M.count (M.bigonErased d)).filter fun o => M.black o).filter
      (fun o => M.vertex o = V) ↔ i ∈ M.blackDarts ∧ i ≠ d ∧ i ≠ M.face d ∧ M.vertex i = V := by
    intro V i
    rw [List.mem_filter,surv,List.mem_filter]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq]
    tauto
  -- the roots after the move, read back before the cut
  have back : ∀ L : List ℕ, (∀ o ∈ L, o ∈ dartCrosswalk M.count (M.bigonErased d)) →
      (L.map (dartCrosswalk M.count (M.bigonErased d)).idxOf).map (rootBigon M hostIn legs root stem fringe d b) =
        L.map (tag1Root M hostIn legs root stem fringe d b) := by
    intro L hL
    rw [List.map_map]
    refine List.map_congr_left fun o ho => ?_
    show tag1Root M hostIn legs root stem fringe d b
      ((dartCrosswalk M.count (M.bigonErased d)).getD ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) 0) = _
    rw [getD_idxOf (hL o ho)]
  -- the second rotation after the cut
  have rot2 : ∀ o ∈ M.blackDarts, M.bigonSplice d (M.rot (M.bigonSplice d (M.rot o))) =
      if M.rot (M.rot o) = d then M.rot (M.rot d)
      else if M.rot (M.rot o) = M.face d then M.rot (M.rot (M.face d)) else M.rot (M.rot o) := fun o oB =>
    blackBigon_cut_rot2 col bb ((M.mem_blackDarts o).mp oB).1 ((M.mem_blackDarts o).mp oB).2
  -- the old COPY node of a vertex, read as a cyclic list of its black darts
  have cyc : ∀ V ∈ M.vertexReps, ∃ bs : List ℕ, bs.Nodup ∧ (∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = V) ∧
      legs V = bs.map root ∧ (∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)) ∧
      ∀ x ∈ bs, ∀ y ∈ bs, root x = root y → x = y := by
    intro V hV
    obtain ⟨bs,p,l,f⟩ := W.copy_rot V hV
    have memb : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = V := fun i => by rw [p.mem_iff]; simp
    exact ⟨bs,p.nodup_iff.mpr (M.blackDarts_nodup.filter _),memb,l,f,fun x hx y hy e =>
      W.root_inj ((memb x).mp hx).1 ((memb y).mp hy).1 e⟩
  -- the new legs of the clearings
  have lAX := tag1ChainAX_legs M legs root d b ndAX
  have lBX := tag1ChainBX_legs M legs root stem fringe d b ndBX
  have lAY := tag1ChainAY_legs M legs root d b ndAY
  have lBY := tag1ChainBY_legs M legs root stem d b ndBY
  have lCX : (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map (·.2.1) =
      ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]).map
        (clearLeg (tag1ChainCX M hostIn legs root stem fringe d b)) := by
    have h := revChain_legs (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0)
      (by rw [clearChain_fst]; exact ndCX)
    rw [clearChain_fst] at h
    exact h
  have lCY : (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) =
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others).map
        (clearLeg (tag1ChainCY M hostIn legs root stem fringe d b)) := by
    have h := revChain_legs (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0)
      (by rw [clearChain_fst]; exact ndCY)
    rw [clearChain_fst] at h
    exact h
  refine step.copy_rot col' nd M.vertex (fun o ho o' ho' => blackBigon_cut_vertex col col' sh bb step ho ho') _ _
    fun v' hv' => ?_
  obtain ⟨vlt,-⟩ : v' < M'.count ∧ M'.vertex v' = v' := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv'
  have oS := step.getD_mem v' vlt
  have tnd : (((dartCrosswalk M.count (M.bigonErased d)).filter fun o => M.black o).filter
      (fun o => M.vertex o = M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0))).Nodup :=
    (nd.filter _).filter _
  by_cases cx : M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0) = M.vertex d
  · -- the vertex `x`: from the dart after `d` to the bare corner `bx`
    have lV : legsBigon M hostIn legs root stem fringe d b v' =
        (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
          ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map
            (·.2.1) := by
      unfold legsBigon srcBigon; exact ite_eq_left_iff.mpr fun h => absurd cx h
    obtain ⟨bs,ndb,memb,l,f,binj⟩ := cyc _ (col.vertex_mem_reps d bb.lt)
    have dIn : d ∈ bs := (memb d).mpr ⟨dB,rfl⟩
    have bxIn : M.rotBefore (M.pair (M.face d)) ∈ bs := (memb _).mpr ⟨bxB,vbx⟩
    have two : 2 ≤ bs.length := by
      have h₁ := List.length_erase_of_mem dIn
      have h₂ := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm dbx)).mpr bxIn)
      omega
    obtain ⟨os,hos⟩ := rotateAt_last ndb (fun i => M.rot (M.rot i)) f dIn _ bxIn (by
      show M.rot (M.rot (M.rotBefore (M.pair (M.face d)))) = d
      rw [rbx]; exact rpe) two
    have hm : (rotateAt d bs).map root =
        root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]) := by
      rw [← rotateAt_map binj dIn,← l]; exact hrx
    have hosx : os.map root = tag1OthersX M legs root d := by
      rw [hos,List.map_cons,List.map_append,List.map_singleton] at hm
      exact List.append_cancel_right (List.cons.inj hm).2
    have ndr : (d :: (os ++ [M.rotBefore (M.pair (M.face d))])).Nodup := by
      rw [← hos]; exact rotateAt_nodup ndb
    have memr : ∀ i, i ∈ d :: (os ++ [M.rotBefore (M.pair (M.face d))]) ↔ i ∈ bs := fun i => by
      rw [← hos]; exact List.mem_rotate
    have frs : ∀ i ∈ d :: (os ++ [M.rotBefore (M.pair (M.face d))]),
        (d :: (os ++ [M.rotBefore (M.pair (M.face d))])).formPerm i = M.rot (M.rot i) := by
      rw [← hos]; intro i hi
      unfold rotateAt at hi ⊢
      rw [List.formPerm_rotate _ ndb]; exact f i (List.mem_rotate.mp hi)
    have ndL := (List.nodup_cons.mp ndr).2
    have memL : ∀ i, i ∈ os ++ [M.rotBefore (M.pair (M.face d))] ↔ i ∈ bs ∧ i ≠ d := fun i => by
      constructor
      · intro hi
        exact ⟨(memr i).mp (List.mem_cons_of_mem _ hi),fun h => (List.nodup_cons.mp ndr).1 (h ▸ hi)⟩
      · rintro ⟨hb,hd⟩
        exact (List.mem_cons.mp ((memr i).mpr hb)).resolve_left hd
    have atX : ∀ i ∈ bs, i ≠ M.face d := fun i hi h => vde (by rw [← ((memb i).mp hi).2,h])
    refine ⟨os ++ [M.rotBefore (M.pair (M.face d))],(List.perm_ext_iff_of_nodup ndL tnd).mpr fun i => ?_,?_,
      fun o ho => ?_⟩
    · first | rw [memL,target,cx] | (rw [memL, target]; dsimp only; rw [cx])
      constructor
      · rintro ⟨hb,hd⟩
        exact ⟨((memb i).mp hb).1,hd,atX i hb,((memb i).mp hb).2⟩
      · rintro ⟨iB,hd,-,iv⟩
        exact ⟨(memb i).mpr ⟨iB,iv⟩,hd⟩
    · have LS : ∀ o ∈ os ++ [M.rotBefore (M.pair (M.face d))], o ∈ dartCrosswalk M.count (M.bigonErased d) :=
        fun o ho => by
          obtain ⟨hb,hd⟩ := (memL o).mp ho
          exact inS o ((memb o).mp hb).1 hd (atX o hb)
      have hbx : tag1Root M hostIn legs root stem fringe d b (M.rotBefore (M.pair (M.face d))) =
          clearLeg (tag1ChainCX M hostIn legs root stem fringe d b) (tag1SideX M legs root stem fringe d b).r := by
        simp only [tag1Root,↓reduceIte]; rfl
      have rX : ∀ o ∈ os, tag1Root M hostIn legs root stem fringe d b o =
          clearLeg (tag1ChainCX M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBX M legs root stem fringe d b)
            (clearLeg (tag1ChainAX M legs root d b) (root o))) := by
        intro o ho
        obtain ⟨hb,-⟩ := (memL o).mp (List.mem_append_left _ ho)
        have vo : M.vertex o = M.vertex d := ((memb o).mp hb).2
        have ob : o ≠ M.rotBefore (M.pair (M.face d)) :=
          (List.nodup_append.mp ndL).2.2 o ho _ List.mem_cons_self
        have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => vde (by rw [← vo,h,vay])
        simp only [tag1Root,ob,oa,vo,↓reduceIte]
      have e2 : (tag1SideX M legs root stem fringe d b).others = os.map (fun o =>
          clearLeg (tag1ChainBX M legs root stem fringe d b) (clearLeg (tag1ChainAX M legs root d b) (root o))) := by
        rw [← lBX,← lAX,← hosx]
        simp only [List.map_map,Function.comp_def]
      rw [lV,lCX,back _ LS,List.map_append,List.map_append,List.map_singleton,List.map_singleton,hbx,e2,
        List.map_congr_left rX]
      simp only [List.map_map,Function.comp_def]
    · obtain ⟨hb,od⟩ := (memL o).mp ho
      obtain ⟨oB,-⟩ := (memb o).mp hb
      have fe := formPerm_erase_of_ne ndr List.mem_cons_self (List.mem_cons_of_mem _ ho) od
      rw [List.erase_cons_head] at fe
      show _ = M.bigonSplice d (M.rot (M.bigonSplice d (M.rot o)))
      rw [fe,frs o (List.mem_cons_of_mem _ ho),frs d List.mem_cons_self,rot2 o oB,
        ite_eq_right (atX _ (by rw [← f o hb]; exact List.formPerm_apply_mem_of_mem hb))]
  · by_cases cy : M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0) = M.vertex (M.face d)
    · -- the vertex `y`: from the bare corner `ay` to the dart before `e`
      have lV : legsBigon M hostIn legs root stem fringe d b v' =
          (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
            ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1) := by
        unfold legsBigon srcBigon
        rw [ite_eq_right_iff.mpr fun h => absurd h cx]
        exact ite_eq_left_iff.mpr fun h => absurd cy h
      obtain ⟨bs,ndb,memb,l,f,binj⟩ := cyc _ (col.vertex_mem_reps _ elt)
      have eIn : M.face d ∈ bs := (memb _).mpr ⟨eB,rfl⟩
      have ayIn : M.rot (M.rot (M.face d)) ∈ bs := (memb _).mpr ⟨ayB,vay⟩
      have two : 2 ≤ bs.length := by
        have h₁ := List.length_erase_of_mem eIn
        have h₂ := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm eay)).mpr ayIn)
        omega
      obtain ⟨os,hos⟩ : ∃ os, rotateAt (M.face d) bs = M.face d :: M.rot (M.rot (M.face d)) :: os :=
        rotateAt_second ndb (fun i => M.rot (M.rot i)) f eIn two
      have hm : (rotateAt (M.face d) bs).map root =
          root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d := by
        rw [← rotateAt_map binj eIn,← l]; exact hry
      have hosy : os.map root = tag1OthersY M legs root d := by
        rw [hos,List.map_cons,List.map_cons] at hm
        exact (List.cons.inj (List.cons.inj hm).2).2
      have ndr : (M.face d :: M.rot (M.rot (M.face d)) :: os).Nodup := by
        rw [← hos]; exact rotateAt_nodup ndb
      have memr : ∀ i, i ∈ M.face d :: M.rot (M.rot (M.face d)) :: os ↔ i ∈ bs := fun i => by
        rw [← hos]; exact List.mem_rotate
      have frs : ∀ i ∈ M.face d :: M.rot (M.rot (M.face d)) :: os,
          (M.face d :: M.rot (M.rot (M.face d)) :: os).formPerm i = M.rot (M.rot i) := by
        rw [← hos]; intro i hi
        unfold rotateAt at hi ⊢
        rw [List.formPerm_rotate _ ndb]; exact f i (List.mem_rotate.mp hi)
      have ndL := (List.nodup_cons.mp ndr).2
      have memL : ∀ i, i ∈ M.rot (M.rot (M.face d)) :: os ↔ i ∈ bs ∧ i ≠ M.face d := fun i => by
        constructor
        · intro hi
          exact ⟨(memr i).mp (List.mem_cons_of_mem _ hi),fun h => (List.nodup_cons.mp ndr).1 (h ▸ hi)⟩
        · rintro ⟨hb,he⟩
          exact (List.mem_cons.mp ((memr i).mpr hb)).resolve_left he
      have atY : ∀ i ∈ bs, i ≠ d := fun i hi h => vde (by rw [← ((memb i).mp hi).2,h])
      refine ⟨M.rot (M.rot (M.face d)) :: os,(List.perm_ext_iff_of_nodup ndL tnd).mpr fun i => ?_,?_,
        fun o ho => ?_⟩
      · first | rw [memL,target,cy] | (rw [memL, target]; dsimp only; rw [cy])
        constructor
        · rintro ⟨hb,he⟩
          exact ⟨((memb i).mp hb).1,atY i hb,he,((memb i).mp hb).2⟩
        · rintro ⟨iB,-,he,iv⟩
          exact ⟨(memb i).mpr ⟨iB,iv⟩,he⟩
      · have LS : ∀ o ∈ M.rot (M.rot (M.face d)) :: os, o ∈ dartCrosswalk M.count (M.bigonErased d) :=
          fun o ho => by
            obtain ⟨hb,he⟩ := (memL o).mp ho
            exact inS o ((memb o).mp hb).1 (atY o hb) he
        have hay : tag1Root M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))) =
            clearLeg (tag1ChainCY M hostIn legs root stem fringe d b) (tag1SideY M legs root stem d b).r := by
          simp only [tag1Root,Ne.symm bxay,↓reduceIte]; rfl
        have rY : ∀ o ∈ os, tag1Root M hostIn legs root stem fringe d b o =
            clearLeg (tag1ChainCY M hostIn legs root stem fringe d b) (clearLeg (tag1ChainBY M legs root stem d b)
              (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
          intro o ho
          obtain ⟨hb,-⟩ := (memL o).mp (List.mem_cons_of_mem _ ho)
          have vo : M.vertex o = M.vertex (M.face d) := ((memb o).mp hb).2
          have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => (List.nodup_cons.mp ndL).1 (h ▸ ho)
          have ox : M.vertex o ≠ M.vertex d := fun h => vde (h.symm.trans vo)
          have ob : o ≠ M.rotBefore (M.pair (M.face d)) := fun h => ox (by rw [h,vbx])
          have hed : M.vertex (M.face d) ≠ M.vertex d := fun h => ox (vo.trans h)
          simp only [tag1Root,ob,oa,vo,hed,↓reduceIte]
        have e2 : (tag1SideY M legs root stem d b).others = os.map (fun o =>
            clearLeg (tag1ChainBY M legs root stem d b) (clearLeg (tag1ChainAY M legs root d b) (root o))) := by
          rw [← lBY,← lAY,← hosy]
          simp only [List.map_map,Function.comp_def]
        rw [lV,lCY,back _ LS,List.map_cons,List.map_cons,hay,e2,List.map_congr_left rY]
        simp only [List.map_map,Function.comp_def]
      · obtain ⟨hb,he⟩ := (memL o).mp ho
        obtain ⟨oB,-⟩ := (memb o).mp hb
        have fe := formPerm_erase_of_ne ndr List.mem_cons_self (List.mem_cons_of_mem _ ho) he
        rw [List.erase_cons_head] at fe
        show _ = M.bigonSplice d (M.rot (M.bigonSplice d (M.rot o)))
        rw [fe,frs o (List.mem_cons_of_mem _ ho),frs _ List.mem_cons_self,rot2 o oB,
          ite_eq_right (atY _ (by rw [← f o hb]; exact List.formPerm_apply_mem_of_mem hb))]
    · -- a vertex away from the move: its COPY node and roots are kept
      have lV : legsBigon M hostIn legs root stem fringe d b v' =
          legs (M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0)) := by
        unfold legsBigon srcBigon
        rw [ite_eq_right_iff.mpr fun h => absurd h cx,ite_eq_right_iff.mpr fun h => absurd h cy]
      obtain ⟨bs,ndb,memb,l,f,-⟩ := cyc _ (col.vertex_mem_reps _ (mem_dartCrosswalk.mp oS).1)
      have away : ∀ i ∈ bs, i ≠ d ∧ i ≠ M.face d := fun i hi =>
        ⟨fun h => cx (by rw [← ((memb i).mp hi).2,h]),fun h => cy (by rw [← ((memb i).mp hi).2,h])⟩
      refine ⟨bs,(List.perm_ext_iff_of_nodup ndb tnd).mpr fun i => ?_,?_,fun o ho => ?_⟩
      · rw [target]
        constructor
        · intro hi
          exact ⟨((memb i).mp hi).1,(away i hi).1,(away i hi).2,((memb i).mp hi).2⟩
        · rintro ⟨iB,-,-,iv⟩
          exact (memb i).mpr ⟨iB,iv⟩
      · have rR : ∀ o ∈ bs, tag1Root M hostIn legs root stem fringe d b o = root o := by
          intro o ho
          have vo := ((memb o).mp ho).2
          have ox : M.vertex o ≠ M.vertex d := fun h => cx (vo.symm.trans h)
          have oy : M.vertex o ≠ M.vertex (M.face d) := fun h => cy (vo.symm.trans h)
          have ob : o ≠ M.rotBefore (M.pair (M.face d)) := fun h => ox (by rw [h,vbx])
          have oa : o ≠ M.rot (M.rot (M.face d)) := fun h => oy (by rw [h,vay])
          simp only [tag1Root,ob,oa,ox,oy,↓reduceIte]
        rw [lV,l,back _ fun o ho => inS o ((memb o).mp ho).1 (away o ho).1 (away o ho).2,List.map_congr_left rR]
      · obtain ⟨oB,-⟩ := (memb o).mp ho
        have hF : M.rot (M.rot o) ∈ bs := by rw [← f o ho]; exact List.formPerm_apply_mem_of_mem ho
        show _ = M.bigonSplice d (M.rot (M.bigonSplice d (M.rot o)))
        rw [f o ho,rot2 o oB,ite_eq_right (away _ hF).1,ite_eq_right (away _ hF).2]

end ReplayTable

end SymPlGH.Record.Direct
