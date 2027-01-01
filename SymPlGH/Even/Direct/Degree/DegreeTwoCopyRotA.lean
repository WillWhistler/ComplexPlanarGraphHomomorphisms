module

public import SymPlGH.Even.Direct.Degree.DegreeTwoCopyRot
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAWritten

/-!
# The COPY legs after the degree-two move of case A follow the rotation

See Section 14. In case A both neighbours keep other edges; the fused COPY node of the merged vertex
lists the leg of `dx'`, then the cleared legs of `x'` read from `dx'`, then the cleared legs of `x` read from `dx`
(`legsA`). These are the roots after the move of the list of `vertexCut_merged`, which follows the rotation after the
cut (`copyRotA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The legs written by a clearing are its old legs read through `clearLeg` of the chain in the plane clearing order,
and the old legs themselves when the cleared stem is bare. -/
theorem clearOthers_clearChain (st : List StripLink) (b K : ℕ) {others : List ℕ} (nd : others.Nodup) :
    clearOthers st others (clearChain b K others 0) =
      others.map fun r => if st = [] then r else clearLeg (revChain (clearChain b K others 0)) r := by
  unfold clearOthers
  by_cases hs : st = []
  · rw [ite_eq_left hs]
    conv_lhs => rw [← List.map_id others]
    refine List.map_congr_left fun r _ => ?_
    rw [ite_eq_left hs]; rfl
  · rw [ite_eq_right hs]
    have := revChain_legs (clearChain b K others 0) (by rw [clearChain_fst]; exact nd)
    rw [this,clearChain_fst]
    refine List.map_congr_left fun r _ => ?_
    rw [ite_eq_right hs]

/-- **The COPY legs after the move of case A follow the rotation** (Section 14). -/
theorem copyRotA {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (hostIn : ℕ → ℕ) {legs : ℕ → List ℕ} {root : ℕ → ℕ} (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (b : ℕ) (rot : M.CopyRot legs root) (rinj : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, root i = root j → i = j) :
    M'.CopyRot (legsA M hostIn legs root stem fringe d b) (rootA M hostIn legs root stem fringe d b) := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,vzx,vzx',vxx',-,-,-,-,-,-⟩ := D
  have survB : ∀ o, o ∈ ((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o) ↔
      o ∈ M.blackDarts ∧ o ≠ M.degreeTwoBlack d ∧ o ≠ M.pair (M.rot (M.degreeTwoBlack d)) := by
    intro o
    rw [degreeTwo_blackSurvivors col z]
    simp
  -- the root after the move, read on a surviving dart
  have rootIdx : ∀ o ∈ dartCrosswalk M.count (M.vertexErased d),
      rootA M hostIn legs root stem fringe d b ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
        rootAt M hostIn legs root stem fringe d b o := fun o ho => by
    rw [rootA_eq_rootAt]; unfold srcA; rw [getD_idxOf ho]
  refine vertexCut_copyRot col col' z step rot _ _ (fun o ho _ vx vx' => ?_)
    (fun v' _ hm => by unfold legsA srcA; exact ite_eq_right hm) ?_
  · rw [rootIdx o ho]
    unfold rootAt
    rw [ite_eq_right (fun e => vx' (by rw [e])),ite_eq_right (fun h => vx h.1),ite_eq_right (fun h => vx' h.1)]
  -- the merged vertex
  obtain ⟨bs,p,l,f⟩ := rot _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dxB).1)
  obtain ⟨bs',p',l',f'⟩ := rot _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dx'B).1)
  have ndb : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have nd' : bs'.Nodup := p'.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have mem : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) :=
    fun i => by rw [p.mem_iff]; simp
  have mem' : ∀ i, i ∈ bs' ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.face (M.degreeTwoBlack d)) :=
    fun i => by rw [p'.mem_iff]; simp
  obtain ⟨ndN,folN⟩ := vertexCut_merged col z ndb nd' mem mem' f f'
  have dxIn : M.pair (M.rot (M.degreeTwoBlack d)) ∈ bs := (mem _).mpr ⟨dxB,rfl⟩
  have dx'In : M.face (M.degreeTwoBlack d) ∈ bs' := (mem' _).mpr ⟨dx'B,rfl⟩
  have injb : ∀ i ∈ bs, ∀ j ∈ bs, root i = root j → i = j := fun i hi j hj e =>
    rinj i ((mem i).mp hi).1 j ((mem j).mp hj).1 e
  have injb' : ∀ i ∈ bs', ∀ j ∈ bs', root i = root j → i = j := fun i hi j hj e =>
    rinj i ((mem' i).mp hi).1 j ((mem' j).mp hj).1 e
  -- the entries after `a` of a list read from `a`
  have tailMem : ∀ {a : ℕ} {l : List ℕ}, l.Nodup → a ∈ l → ∀ o, o ∈ (rotateAt a l).tail ↔ o ∈ l ∧ o ≠ a :=
    fun {a l} nd ha o => by
      rw [(rotateAt_tail_perm ha).mem_iff,nd.mem_erase_iff]
      exact and_comm
  have tailNd : ∀ {a : ℕ} {l : List ℕ}, l.Nodup → (rotateAt a l).tail.Nodup := fun nd => (rotateAt_nodup nd).tail
  -- the legs at `x'` and at `x`, read from `dx'` and from `dx`
  have tl' : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail =
      (rotateAt (M.face (M.degreeTwoBlack d)) bs').tail.map root := by
    rw [l',rotateAt_map injb' dx'In,← List.map_tail]
  have tl : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail =
      (rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).tail.map root := by
    rw [l,rotateAt_map injb dxIn,← List.map_tail]
  have ndR' : ((rotateAt (M.face (M.degreeTwoBlack d)) bs').tail.map root).Nodup :=
    (tailNd nd').map_on fun i hi j hj e =>
      injb' i ((tailMem nd' dx'In i).mp hi).1 j ((tailMem nd' dx'In j).mp hj).1 e
  have ndR : ((rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).tail.map root).Nodup :=
    (tailNd ndb).map_on fun i hi j hj e =>
      injb i ((tailMem ndb dxIn i).mp hi).1 j ((tailMem ndb dxIn j).mp hj).1 e
  have inS : ∀ o ∈ M.face (M.degreeTwoBlack d) :: ((rotateAt (M.face (M.degreeTwoBlack d)) bs').tail ++
      (rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).tail), o ∈ dartCrosswalk M.count (M.vertexErased d) := by
    intro o ho
    have oSurv : o ∈ M.blackDarts ∧ o ≠ M.degreeTwoBlack d ∧ o ≠ M.pair (M.rot (M.degreeTwoBlack d)) := by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨dx'B,fun e => vzx' (by rw [e]),fun e => vxx' (by rw [e])⟩
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨oIn,-⟩ := (tailMem nd' dx'In o).mp ho
        obtain ⟨oB,ov⟩ := (mem' o).mp oIn
        exact ⟨oB,fun e => vzx' (by subst e; exact ov),fun e => vxx' (by rw [← e,ov])⟩
      · obtain ⟨oIn,ox⟩ := (tailMem ndb dxIn o).mp ho
        obtain ⟨oB,ov⟩ := (mem o).mp oIn
        exact ⟨oB,fun e => vzx (by subst e; exact ov),ox⟩
    exact (List.mem_filter.mp ((survB o).mpr oSurv)).1
  refine ⟨_,(List.perm_ext_iff_of_nodup ndN (((dartCrosswalk_nodup _ _).filter _).filter _)).mpr fun i => ?_,
    fun v' _ hm => ?_,folN⟩
  · rw [List.mem_filter,survB,decide_eq_true_eq,cutClass_merged col z i,List.mem_cons,List.mem_append,
      tailMem nd' dx'In,tailMem ndb dxIn,mem,mem']
    constructor
    · rintro (rfl | ⟨⟨iB,iv⟩,-⟩ | ⟨⟨iB,iv⟩,ix⟩)
      · exact ⟨⟨dx'B,fun e => vzx' (by rw [e]),fun e => vxx' (by rw [e])⟩,Or.inr rfl⟩
      · exact ⟨⟨iB,fun e => vzx' (by subst e; exact iv),fun e => vxx' (by rw [← e,iv])⟩,Or.inr iv⟩
      · exact ⟨⟨iB,fun e => vzx (by subst e; exact iv),ix⟩,Or.inl iv⟩
    · rintro ⟨⟨iB,-,ix⟩,iv | iv⟩
      · exact Or.inr (Or.inr ⟨⟨iB,iv⟩,ix⟩)
      · by_cases ix' : i = M.face (M.degreeTwoBlack d)
        · exact Or.inl ix'
        · exact Or.inr (Or.inl ⟨⟨iB,iv⟩,ix'⟩)
  · -- the legs of the fused COPY node are the roots of the merged list
    have lA : legsA M hostIn legs root stem fringe d b v' = legName (M.name (M.face (M.degreeTwoBlack d))) ::
        (clearOthers (stem (M.face (M.degreeTwoBlack d)))
          ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail)
          (chainX'A M legs root d b) ++
        clearOthers (stemXA M hostIn stem fringe d b)
          ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
            (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (chainXA M legs root d b)) := by
      unfold legsA srcA; exact ite_eq_left hm
    rw [lA,List.map_map]
    have back : ∀ L : List ℕ, (∀ o ∈ L, o ∈ dartCrosswalk M.count (M.vertexErased d)) →
        L.map ((rootA M hostIn legs root stem fringe d b) ∘ (dartCrosswalk M.count (M.vertexErased d)).idxOf) =
          L.map (rootAt M hostIn legs root stem fringe d b) := fun L hL =>
      List.map_congr_left fun o ho => by simp only [Function.comp_apply,rootIdx o (hL o ho)]
    rw [back _ inS,List.map_cons,List.map_append]
    have r₀ : rootAt M hostIn legs root stem fringe d b (M.face (M.degreeTwoBlack d)) =
        legName (M.name (M.face (M.degreeTwoBlack d))) := by
      unfold rootAt; exact ite_eq_left rfl
    rw [r₀]
    congr 1
    congr 1
    · -- the cleared legs of `x'`
      unfold chainX'A
      rw [tl',clearOthers_clearChain _ _ _ ndR',List.map_map]
      refine List.map_congr_left fun o ho => ?_
      obtain ⟨oIn,ox'⟩ := (tailMem nd' dx'In o).mp ho
      have ov := ((mem' o).mp oIn).2
      have r₁ : rootAt M hostIn legs root stem fringe d b o = if stem (M.face (M.degreeTwoBlack d)) = [] then root o
          else clearLeg (revChain (chainX'A M legs root d b)) (root o) := by
        unfold rootAt
        rw [ite_eq_right ox',ite_eq_right (show ¬(M.vertex o = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
          stemXA M hostIn stem fringe d b ≠ []) from fun h => vxx' (h.1.symm.trans ov))]
        by_cases hs : stem (M.face (M.degreeTwoBlack d)) = []
        · rw [ite_eq_right (show ¬(M.vertex o = M.vertex (M.face (M.degreeTwoBlack d)) ∧
            stem (M.face (M.degreeTwoBlack d)) ≠ []) from fun h => h.2 hs),ite_eq_left hs]
        · rw [ite_eq_left (show M.vertex o = M.vertex (M.face (M.degreeTwoBlack d)) ∧
            stem (M.face (M.degreeTwoBlack d)) ≠ [] from ⟨ov,hs⟩),ite_eq_right hs]
      rw [r₁]
      unfold chainX'A
      rw [tl']
      rfl
    · -- the cleared legs of `x`
      unfold chainXA
      rw [tl,clearOthers_clearChain _ _ _ ndR,List.map_map]
      refine List.map_congr_left fun o ho => ?_
      obtain ⟨oIn,-⟩ := (tailMem ndb dxIn o).mp ho
      have ov := ((mem o).mp oIn).2
      have ox' : o ≠ M.face (M.degreeTwoBlack d) := fun e => vxx' (by rw [← ov,e])
      have r₁ : rootAt M hostIn legs root stem fringe d b o = if stemXA M hostIn stem fringe d b = [] then root o
          else clearLeg (revChain (chainXA M legs root d b)) (root o) := by
        unfold rootAt
        rw [ite_eq_right ox']
        by_cases hs : stemXA M hostIn stem fringe d b = []
        · rw [ite_eq_right (show ¬(M.vertex o = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
            stemXA M hostIn stem fringe d b ≠ []) from fun h => h.2 hs),
            ite_eq_right (show ¬(M.vertex o = M.vertex (M.face (M.degreeTwoBlack d)) ∧
              stem (M.face (M.degreeTwoBlack d)) ≠ []) from fun h => vxx' (ov.symm.trans h.1)),ite_eq_left hs]
        · rw [ite_eq_left (show M.vertex o = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
            stemXA M hostIn stem fringe d b ≠ [] from ⟨ov,hs⟩),ite_eq_right hs]
      rw [r₁]
      unfold chainXA
      rw [tl]
      rfl

end SymPlGH.Record.Direct
