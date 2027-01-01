module

public import SymPlGH.Even.Direct.Degree.DegreeTwoCopyRot
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCNodes

/-!
# The COPY legs after the degree-two move of case C follow the rotation

See Section 14. In case C the neighbour `x'` has the single black dart
`dx'`, the survivor `dx'` carries the corner of `dx`, and the merged vertex keeps the COPY node of `x` (`legsC`, renamed
by `renameC`). Read from `dx`, the black darts of `x` with `dx'` in place of `dx` are the list of `vertexCut_merged` with
no dart of `x'` after `dx'`, so the legs of `x` follow the rotation after the cut (`tag0WriteC_copyRot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- **The COPY legs after the move of case C follow the rotation** (Section 14). -/
theorem tag0WriteC_copyRot {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {legs : ℕ → List ℕ} {root : ℕ → ℕ} (rot : M.CopyRot legs root) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) :
    M'.CopyRot (legsC M hostIn legs stem d) (rootC M hostIn root stem d) := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,vzx,vzx',vxx',-,-,-,-,-,-⟩ := D
  have onlyX' := tagB_onlyX col legs root (copyLegs_of_copyRot rot) dx'B one
  have survB : ∀ o, o ∈ ((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o) ↔
      o ∈ M.blackDarts ∧ o ≠ M.degreeTwoBlack d ∧ o ≠ M.pair (M.rot (M.degreeTwoBlack d)) := by
    intro o
    rw [degreeTwo_blackSurvivors col z]
    simp
  have dx'S : M.face (M.degreeTwoBlack d) ∈ dartCrosswalk M.count (M.vertexErased d) := by
    have := (z.facts col).2.2.2.2.2.2.2.1
    exact mem_dartCrosswalk.mpr ⟨((M.mem_blackDarts _).mp dx'B).1,this⟩
  -- the legs and roots before the renaming
  have h₀ : M'.CopyRot (fun v => if M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v 0) =
        M.vertex (M.pair d) then legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))
      else legs (M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v 0)))
      (fun k => root (physC M d ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))) := by
    refine vertexCut_copyRot col col' z step rot _ _ (fun o ho _ _ vx' => ?_)
      (fun v' _ hm => ite_eq_right hm) ?_
    · simp only [getD_idxOf ho,physC]
      rw [ite_eq_right (fun e => vx' (by rw [e]))]
    -- the merged vertex: the black darts of `x` read from `dx`, with `dx'` in place of `dx`
    obtain ⟨bs,p,l,f⟩ := rot _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dxB).1)
    obtain ⟨bs',p',-,f'⟩ := rot _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dx'B).1)
    have ndb : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
    have nd' : bs'.Nodup := p'.nodup_iff.mpr (M.blackDarts_nodup.filter _)
    have mem : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) :=
      fun i => by rw [p.mem_iff]; simp
    have mem' : ∀ i, i ∈ bs' ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.face (M.degreeTwoBlack d)) :=
      fun i => by rw [p'.mem_iff]; simp
    obtain ⟨ndN,folN⟩ := vertexCut_merged col z ndb nd' mem mem' f f'
    -- `x'` has no black dart but `dx'`
    have dx'In : M.face (M.degreeTwoBlack d) ∈ bs' := (mem' _).mpr ⟨dx'B,rfl⟩
    have tailX' : (rotateAt (M.face (M.degreeTwoBlack d)) bs').tail = [] := by
      obtain ⟨A,hA⟩ := rotateAt_head dx'In
      have ndA : (M.face (M.degreeTwoBlack d) :: A).Nodup := hA ▸ rotateAt_nodup nd'
      rw [hA,List.tail_cons]
      refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
      have yIn : y ∈ bs' := by
        have : y ∈ rotateAt (M.face (M.degreeTwoBlack d)) bs' := by rw [hA]; exact List.mem_cons_of_mem _ hy
        unfold rotateAt at this
        exact List.mem_rotate.mp this
      have := onlyX' y ((mem' y).mp yIn).1 ((mem' y).mp yIn).2
      subst this
      exact (List.nodup_cons.mp ndA).1 hy
    rw [tailX',List.nil_append] at ndN folN
    have dxIn : M.pair (M.rot (M.degreeTwoBlack d)) ∈ bs := (mem _).mpr ⟨dxB,rfl⟩
    obtain ⟨B,hB⟩ := rotateAt_head dxIn
    rw [hB,List.tail_cons] at ndN folN
    have ndB : (M.pair (M.rot (M.degreeTwoBlack d)) :: B).Nodup := hB ▸ rotateAt_nodup ndb
    -- `dx'` in place of `dx`
    set rep : ℕ → ℕ := fun t => if t = M.pair (M.rot (M.degreeTwoBlack d)) then M.face (M.degreeTwoBlack d) else t
      with hrep
    have repB : B.map rep = B := by
      conv_rhs => rw [← List.map_id B]
      refine List.map_congr_left fun t ht => ?_
      have : t ≠ M.pair (M.rot (M.degreeTwoBlack d)) := fun e => (List.nodup_cons.mp ndB).1 (e ▸ ht)
      simp only [hrep,this,↓reduceIte,id]
    have rotl : (bs.map rep).IsRotated (M.face (M.degreeTwoBlack d) :: B) := by
      have h1 : (rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).map rep = M.face (M.degreeTwoBlack d) :: B := by
        rw [hB,List.map_cons,repB]
        simp only [hrep,↓reduceIte]
      rw [← h1]
      exact ((rotateAt_isRotated _ _).map rep).symm
    have ndL : (bs.map rep).Nodup := rotl.nodup_iff.mpr ndN
    have physRep : ∀ t ∈ bs, physC M d (rep t) = t := by
      intro t ht
      by_cases tx : t = M.pair (M.rot (M.degreeTwoBlack d))
      · subst tx
        simp only [hrep,physC,↓reduceIte]
      · have tx' : t ≠ M.face (M.degreeTwoBlack d) := fun e => vxx' (by rw [← ((mem t).mp ht).2,e])
        simp only [hrep,physC,tx,tx',↓reduceIte]
    have inS : ∀ i ∈ bs.map rep, i ∈ dartCrosswalk M.count (M.vertexErased d) := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
      by_cases tx : t = M.pair (M.rot (M.degreeTwoBlack d))
      · subst tx; simp only [hrep,↓reduceIte]; exact dx'S
      · simp only [hrep,tx,↓reduceIte]
        obtain ⟨tB,tv⟩ := (mem t).mp ht
        exact (List.mem_filter.mp ((survB t).mpr ⟨tB,fun e => vzx (by subst e; exact tv),tx⟩)).1
    refine ⟨bs.map rep,(List.perm_ext_iff_of_nodup ndL (((dartCrosswalk_nodup _ _).filter _).filter _)).mpr
      fun i => ?_,fun v' _ hm => ?_,fun o ho => ?_⟩
    · rw [List.mem_filter,survB,decide_eq_true_eq,cutClass_merged col z i,List.mem_map]
      constructor
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨tB,tv⟩ := (mem t).mp ht
        by_cases tx : t = M.pair (M.rot (M.degreeTwoBlack d))
        · subst tx
          have rdx : rep (M.pair (M.rot (M.degreeTwoBlack d))) = M.face (M.degreeTwoBlack d) := by
            simp only [hrep,↓reduceIte]
          rw [rdx]
          exact ⟨⟨dx'B,fun e => vzx' (by rw [e]),fun e => vxx' (by rw [e])⟩,Or.inr rfl⟩
        · have rt : rep t = t := by simp only [hrep,tx,↓reduceIte]
          rw [rt]
          exact ⟨⟨tB,fun e => vzx (by subst e; exact tv),tx⟩,Or.inl tv⟩
      · rintro ⟨⟨iB,-,ix⟩,iv | iv⟩
        · exact ⟨i,(mem i).mpr ⟨iB,iv⟩,by simp only [hrep,ix,↓reduceIte]⟩
        · have := onlyX' i iB iv
          subst this
          exact ⟨_,dxIn,by simp only [hrep,↓reduceIte]⟩
    · show (if M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0) = M.vertex (M.pair d) then
          legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))
        else legs (M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0))) = _
      rw [ite_eq_left hm,l,List.map_map,List.map_map]
      refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply,getD_idxOf (inS _ (List.mem_map_of_mem ht)),physRep t ht]
    · rw [List.formPerm_eq_of_isRotated ndL rotl]
      exact folN o (rotl.mem_iff.mp ho)
  exact copyRot_map h₀ (renameC M hostIn stem d)

end SymPlGH.Record.Direct
