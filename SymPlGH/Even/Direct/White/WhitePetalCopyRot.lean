module

public import SymPlGH.Even.Direct.Degree.DegreeTwoCopyRotA
public import SymPlGH.Even.Direct.White.WhitePetalNextData
public import SymPlGH.Even.Direct.White.WhitePetalCut

/-!
# The COPY legs after the move of a white leaf petal follow the rotation

See Section 14. The cut of a white leaf petal at `d` erases the leaf
(`d`, `rot d`) and, at the hub, the corner `P_i = pair d` with the white dart after it: the black dart before `P_i`
around the hub is followed by `P_j = face (rot d) = rot (rot (pair d))`, and every other black survivor keeps its
successor (`whitePetal_cut_rot2`). So the black darts of the hub read from `P_j`, without `P_i`, follow the rotation after
the cut, and the legs of the hub after the move (the leg of `P_j`, then the cleared legs of the hub read from `P_j`
without that of `P_i`, `legs4`) are their roots (`copyRot4`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The second rotation after the cut of a white leaf petal** (Lemma 14.11): at a black survivor `o` other than
`pair d`, the second rotation target passes over `pair d`. -/
theorem whitePetal_cut_rot2 {M : LiveMap} (col : M.Coloured) {d : ℕ} (w : M.WhitePetalAt d) {o : ℕ}
    (olt : o < M.count) (bo : M.black o = true) (oa : o ≠ M.pair d) :
    M.vertexSplice d (M.rot (M.vertexSplice d (M.rot o))) =
      if M.rot (M.rot o) = M.pair d then M.rot (M.rot (M.pair d)) else M.rot (M.rot o) := by
  have alt := col.pairLt d w.lt
  have dvlt := col.rotLt d w.lt
  have wo : M.black (M.rot o) = false := by rw [col.black_rot o olt,bo]; rfl
  have ba : M.black (M.pair d) = true := by rw [col.blackPair d w.lt,w.white]; rfl
  have wpr : M.black (M.pair (M.rot d)) = false := by
    rw [col.blackPair _ dvlt,col.black_rot d w.lt,w.white]; rfl
  have Fb : M.black (M.rot (M.rot o)) = true := by rw [col.black_rot _ (col.rotLt o olt),wo]; rfl
  have r₁ : M.rot o ≠ M.pair d := fun h => by rw [h,ba] at wo; cases wo
  have r₂ : M.rot o ≠ M.pair (M.rot d) := fun h =>
    oa (col.rotInj _ olt _ alt (by rw [h,w.fold]))
  have F₂ : M.rot (M.rot o) ≠ M.pair (M.rot d) := fun h => by rw [h,wpr] at Fb; cases Fb
  have s₁ : M.vertexSplice d (M.rot o) = M.rot o := by
    unfold vertexSplice; rw [ite_eq_right r₁,ite_eq_right r₂]
  rw [s₁]
  unfold vertexSplice
  by_cases h : M.rot (M.rot o) = M.pair d
  · rw [ite_eq_left h,ite_eq_left h,← w.fold]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right F₂]

/-- **The COPY legs after the move of a white leaf petal follow the rotation** (Section 14): when the legs
before the cut follow the rotation and the roots of the corners are distinct, the legs after the move (`legs4`) are the
roots after the move (`root4`) of the black darts at each vertex, in the order of the rotation after the cut. -/
theorem copyRot4 {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {legs : ℕ → List ℕ} {root : ℕ → ℕ} (stem : ℕ → List StripLink) (base : ℕ) (rot : M.CopyRot legs root)
    (rinj : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, root i = root j → i = j) :
    M'.CopyRot (legs4 M legs root stem d base) (root4 M legs root stem d base) := by
  obtain ⟨alt,dvlt,blt,ba,bdv,bb,-,fb,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have survB : ∀ o, o ∈ ((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o) ↔
      o ∈ M.blackDarts ∧ o ≠ M.pair d ∧ o ≠ M.rot d := by
    intro o
    rw [whitePetal_blackSurvivors col sh w]
    simp
  have rootIdx : ∀ o ∈ dartCrosswalk M.count (M.vertexErased d),
      root4 M legs root stem d base ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
        if o = M.face (M.rot d) then legName (M.name (M.face (M.rot d)))
        else if M.vertex o = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ [] then
          clearLeg (revChain (tag4Chain M legs root d base)) (root o)
        else root o := fun o ho => by
    unfold root4 srcA; rw [getD_idxOf ho]
  refine step.copy_rot col' nd M.vertex (fun o ho o' ho' => whitePetal_cut_vertex col col' w step ho ho') _ _
    fun v' hv' => ?_
  obtain ⟨vlt,-⟩ : v' < M'.count ∧ M'.vertex v' = v' := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv'
  have oS := step.getD_mem v' vlt
  have oLt := (mem_dartCrosswalk.mp oS).1
  have notLeaf : M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) ≠ M.vertex d := by
    intro h
    rcases w.atLeaf col oLt h with e | e <;> exact (mem_dartCrosswalk.mp oS).2 (by rw [e]; simp [vertexErased])
  have Vrep := col.vertex_mem_reps _ oLt
  have legsDef : legs4 M legs root stem d base v' =
      if M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) = M.vertex (M.pair d) then
        legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base
      else legs (M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0)) := rfl
  rw [legsDef]
  generalize hV : M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) = V at Vrep notLeaf ⊢
  obtain ⟨bs,p,l,f⟩ := rot V Vrep
  have ndb : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have memb : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = V := fun i => by rw [p.mem_iff]; simp
  have tnd : (((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o).filter
      (fun o => M.vertex o = V)).Nodup := (nd.filter _).filter _
  have inS : ∀ i, i ∈ M.blackDarts → i ≠ M.pair d → i ≠ M.rot d → i ∈ dartCrosswalk M.count (M.vertexErased d) :=
    fun i hi h₁ h₂ => (List.mem_filter.mp ((survB i).mpr ⟨hi,h₁,h₂⟩)).1
  have dvAway : ∀ i, M.vertex i = V → i ≠ M.rot d := fun i hi e => notLeaf (by rw [← hi,e,vdv])
  by_cases hx : V = M.vertex (M.pair d)
  · -- the hub: the black darts read from `P_j`, without `P_i`
    rw [ite_eq_left hx]
    have aIn : M.pair d ∈ bs := (memb _).mpr ⟨(M.mem_blackDarts _).mpr ⟨alt,ba⟩,hx.symm⟩
    have bIn : M.face (M.rot d) ∈ bs := (memb _).mpr ⟨(M.mem_blackDarts _).mpr ⟨blt,bb⟩,by rw [vb,hx]⟩
    have Fa : M.rot (M.rot (M.pair d)) = M.face (M.rot d) := fb.symm
    obtain ⟨mid,hmid⟩ := rotateAt_last ndb (fun i => M.rot (M.rot i)) f bIn (M.pair d) aIn Fa
      (by
        have : [M.face (M.rot d),M.pair d].Subperm bs := by
          refine List.subperm_of_subset (List.nodup_cons.mpr ⟨by simpa using hub,List.nodup_singleton _⟩) ?_
          intro x hx'
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx'
          rcases hx' with rfl | rfl
          · exact bIn
          · exact aIn
        simpa using this.length_le)
    have ndR : (M.face (M.rot d) :: (mid ++ [M.pair d])).Nodup := hmid ▸ rotateAt_nodup ndb
    have fpR : ∀ o ∈ M.face (M.rot d) :: (mid ++ [M.pair d]),
        (M.face (M.rot d) :: (mid ++ [M.pair d])).formPerm o = M.rot (M.rot o) := by
      intro o ho
      rw [← hmid] at ho ⊢
      unfold rotateAt at ho ⊢
      rw [List.formPerm_rotate _ ndb]
      exact f o (List.mem_rotate.mp ho)
    have mem_r : ∀ o, o ∈ M.face (M.rot d) :: (mid ++ [M.pair d]) ↔ o ∈ bs := fun o => by
      rw [← hmid]; unfold rotateAt; exact List.mem_rotate
    have aMid : M.pair d ∉ mid := fun h =>
      (List.nodup_append.mp (List.nodup_cons.mp ndR).2).2.2 _ h _ List.mem_cons_self rfl
    have erEq : (M.face (M.rot d) :: (mid ++ [M.pair d])).erase (M.pair d) = M.face (M.rot d) :: mid := by
      rw [List.erase_cons_tail (by simpa using hub),List.erase_append_right _ aMid,List.erase_cons_head,
        List.append_nil]
    have ndL : (M.face (M.rot d) :: mid).Nodup := erEq ▸ ndR.erase _
    have memL : ∀ o, o ∈ M.face (M.rot d) :: mid ↔ o ∈ bs ∧ o ≠ M.pair d := fun o => by
      rw [← erEq,ndR.mem_erase_iff,mem_r]
      exact and_comm
    refine ⟨M.face (M.rot d) :: mid,(List.perm_ext_iff_of_nodup ndL tnd).mpr fun i => ?_,?_,fun o ho => ?_⟩
    · rw [memL,memb,List.mem_filter,survB,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨iB,iv⟩,ia⟩
        exact ⟨⟨iB,ia,dvAway i iv⟩,iv⟩
      · rintro ⟨⟨iB,ia,-⟩,iv⟩
        exact ⟨⟨iB,iv⟩,ia⟩
    · -- the legs of the hub
      have rootMap : ∀ o ∈ M.face (M.rot d) :: mid,
          root4 M legs root stem d base ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
            if o = M.face (M.rot d) then legName (M.name (M.face (M.rot d)))
            else if stem (M.face (M.rot d)) = [] then root o
            else clearLeg (revChain (tag4Chain M legs root d base)) (root o) := by
        intro o ho
        obtain ⟨oIn,oa⟩ := (memL o).mp ho
        obtain ⟨oB,ov⟩ := (memb o).mp oIn
        rw [rootIdx o (inS o oB oa (dvAway o ov))]
        by_cases ob : o = M.face (M.rot d)
        · rw [ite_eq_left ob,ite_eq_left ob]
        · rw [ite_eq_right ob,ite_eq_right ob]
          by_cases hs : stem (M.face (M.rot d)) = []
          · rw [ite_eq_right (fun h => h.2 hs),ite_eq_left hs]
          · rw [ite_eq_left ⟨by rw [ov,hx],hs⟩,ite_eq_right hs]
      rw [List.map_map,List.map_cons]
      have head := rootMap _ List.mem_cons_self
      rw [ite_eq_left rfl] at head
      simp only [Function.comp_apply]
      rw [head]
      congr 1
      have legsHub : legs (M.vertex (M.face (M.rot d))) = bs.map root := by rw [vb,← hx,l]
      have injb : ∀ i ∈ bs, ∀ j ∈ bs, root i = root j → i = j := fun i hi j hj e =>
        rinj i ((memb i).mp hi).1 j ((memb j).mp hj).1 e
      have tl : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
          (mid ++ [M.pair d]).map root := by
        rw [legsHub,rotateAt_map injb bIn,hmid,List.map_cons,List.tail_cons]
      have ndTl : ((mid ++ [M.pair d]).map root).Nodup :=
        (List.nodup_cons.mp ndR).2.map_on fun i hi j hj e =>
          injb i ((mem_r i).mp (List.mem_cons_of_mem _ hi)) j ((mem_r j).mp (List.mem_cons_of_mem _ hj)) e
      unfold tag4OtherLegs tag4Chain
      rw [tl,clearOthers_clearChain _ _ _ ndTl,List.map_append,List.map_append]
      simp only [List.map_cons,List.map_nil,List.dropLast_concat]
      rw [List.map_map]
      refine List.map_congr_left fun o ho => ?_
      have hoL : o ∈ M.face (M.rot d) :: mid := List.mem_cons_of_mem _ ho
      have ob : o ≠ M.face (M.rot d) := fun e => (List.nodup_cons.mp ndL).1 (e ▸ ho)
      simp only [Function.comp_apply]
      rw [rootMap o hoL,ite_eq_right ob]
      unfold tag4Chain
      rw [tl]
      simp only [List.map_append,List.map_cons,List.map_nil]
    · obtain ⟨oIn,oa⟩ := (memL o).mp ho
      obtain ⟨oB,-⟩ := (memb o).mp oIn
      have hoR : o ∈ M.face (M.rot d) :: (mid ++ [M.pair d]) := (mem_r o).mpr oIn
      rw [← erEq,formPerm_erase_of_ne ndR (by simp) hoR oa,fpR o hoR,
        fpR _ (by simp),whitePetal_cut_rot2 col w ((M.mem_blackDarts o).mp oB).1 ((M.mem_blackDarts o).mp oB).2 oa]
  · -- a vertex away from the hub
    rw [ite_eq_right hx]
    refine ⟨bs,(List.perm_ext_iff_of_nodup ndb tnd).mpr fun i => ?_,?_,fun o ho => ?_⟩
    · rw [memb,List.mem_filter,survB,decide_eq_true_eq]
      constructor
      · rintro ⟨iB,iv⟩
        exact ⟨⟨iB,fun e => hx (by rw [← iv,e]),dvAway i iv⟩,iv⟩
      · rintro ⟨⟨iB,-,-⟩,iv⟩
        exact ⟨iB,iv⟩
    · rw [l,List.map_map]
      refine List.map_congr_left fun o ho => ?_
      obtain ⟨oB,ov⟩ := (memb o).mp ho
      have oa : o ≠ M.pair d := fun e => hx (by rw [← ov,e])
      have ob : o ≠ M.face (M.rot d) := fun e => hx (by rw [← ov,e,vb])
      simp only [Function.comp_apply]
      rw [rootIdx o (inS o oB oa (dvAway o ov)),ite_eq_right ob,
        ite_eq_right (fun h => hx (by rw [← ov,h.1]))]
    · obtain ⟨oB,ov⟩ := (memb o).mp ho
      have oa : o ≠ M.pair d := fun e => hx (by rw [← ov,e])
      have olt := ((M.mem_blackDarts o).mp oB).1
      have Fv : M.vertex (M.rot (M.rot o)) = V := by rw [col.vertex_rot _ (col.rotLt o olt),col.vertex_rot o olt,ov]
      rw [f o ho,whitePetal_cut_rot2 col w olt ((M.mem_blackDarts o).mp oB).2 oa,
        ite_eq_right (fun h => hx (by rw [← Fv,h]))]

end SymPlGH.Record.Direct
