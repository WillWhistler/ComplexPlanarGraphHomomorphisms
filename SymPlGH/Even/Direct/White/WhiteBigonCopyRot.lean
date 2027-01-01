module

public import SymPlGH.Even.Direct.CopyRotCut
public import SymPlGH.Even.Direct.White.WhiteBigonCut
public import SymPlGH.Even.Direct.White.WhiteBigonBareNext

/-!
# The COPY legs after the cut of a white bigon follow the rotation

See Section 14. At the cut of a white bigon each endpoint loses its deleted
corner and keeps the rest of its star: at a black survivor the second rotation target after the cut is the second
rotation before it, the deleted corner passed over (`bigon_cut_rot2`, `bigonSplice_pairs`). So at an endpoint the list
of the black darts without the deleted corner follows the rotation after the cut (`formPerm_erase_of_ne`), and the
COPY legs after the move, the old legs without the root of the deleted corner, are the roots of that list
(`whiteBigon_copyRot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- **The splice of a white bigon at a deleted corner is the second rotation of the corner**
(Theorem 14.10): the mate of
`d` continues to `rot (rot (pair d))`, the mate of `face d` to `rot (rot (pair (face d)))`. -/
theorem bigonSplice_pairs {M : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d) :
    M.bigonSplice d (M.pair d) = M.rot (M.rot (M.pair d)) ∧
      M.bigonSplice d (M.pair (M.face d)) = M.rot (M.rot (M.pair (M.face d))) := by
  have elt : M.face d < M.count := col.face_lt d b.lt
  have ne : M.pair (M.face d) ≠ M.pair d := fun h => (b.apart 0).1 h.symm
  constructor
  · simp only [LiveMap.bigonSplice,↓reduceIte]
    show M.rot (M.pair (M.pair (M.face d))) = M.rot (M.rot (M.pair d))
    rw [col.pairPair _ elt]
    rfl
  · simp only [LiveMap.bigonSplice,ne,↓reduceIte]
    show M.rot (M.pair (M.pair d)) = M.rot (M.rot (M.pair (M.face d)))
    rw [col.pairPair _ b.lt]
    exact congrArg M.rot b.two.symm

/-- **The second rotation after the cut of a white bigon** (Theorem 14.10): at a black survivor `o`
the rotation target is
the white dart `rot o`, untouched by the splice, so the second rotation target is the splice of `rot (rot o)`. -/
theorem bigon_cut_rot2 {M : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d) {o : ℕ} (olt : o < M.count)
    (bo : M.black o = true) :
    M.bigonSplice d (M.rot (M.bigonSplice d (M.rot o))) = M.bigonSplice d (M.rot (M.rot o)) := by
  have elt : M.face d < M.count := col.face_lt d b.lt
  have wo : M.black (M.rot o) = false := by rw [col.black_rot o olt,bo]; rfl
  have bp : M.black (M.pair d) = true := by rw [col.blackPair d b.lt,b.white]; rfl
  have bpf : M.black (M.pair (M.face d)) = true := by
    rw [col.blackPair _ elt,col.blackFace d b.lt,b.white]; rfl
  rw [M.bigonSplice_of_ne d (M.rot o) (fun h => by rw [h,bp] at wo; cases wo)
    (fun h => by rw [h,bpf] at wo; cases wo)]

/-- **The COPY legs after the cut of a white bigon follow the rotation** (Section 14): when the legs of the COPY
nodes before the cut follow the rotation and the roots of the corners are distinct, the legs after the move
(`legsW`: at each endpoint the old legs without the root of the deleted corner) are the roots of the surviving black
darts at the vertex, in the order of the rotation after the cut. -/
theorem whiteBigon_copyRot {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {legs : ℕ → List ℕ} {root : ℕ → ℕ} (rot : M.CopyRot legs root)
    (rinj : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, root i = root j → i = j) :
    M'.CopyRot (legsW M legs root d) (fun k => root ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)) := by
  have nd : (dartCrosswalk M.count (M.bigonErased d)).Nodup := dartCrosswalk_nodup _ _
  obtain ⟨⟨pB,qB,-,-⟩,-,-,⟨-,-,vPQ⟩⟩ := b.byShore col sh
  have surv := bigon_blackSurvivors col b
  -- the splice at the deleted corners
  have spl : ∀ t, M.bigonSplice d t = if t = M.bigonP d then M.rot (M.rot (M.bigonP d))
      else if t = M.bigonQ d then M.rot (M.rot (M.bigonQ d)) else t := by
    intro t
    obtain ⟨s₁,s₂⟩ := bigonSplice_pairs col b
    have hP := (M.bigonPQ_iff d (M.bigonP d)).mp (Or.inl rfl)
    have hQ := (M.bigonPQ_iff d (M.bigonQ d)).mp (Or.inr rfl)
    by_cases tP : t = M.bigonP d
    · subst tP
      rw [ite_eq_left rfl]
      rcases hP with h | h <;> rw [h]
      · exact s₁
      · exact s₂
    · rw [ite_eq_right tP]
      by_cases tQ : t = M.bigonQ d
      · subst tQ
        rw [ite_eq_left rfl]
        rcases hQ with h | h <;> rw [h]
        · exact s₁
        · exact s₂
      · rw [ite_eq_right tQ]
        have := (M.bigonPQ_iff d t).not.mp (by tauto)
        exact M.bigonSplice_of_ne d t (fun e => this (Or.inl e)) (fun e => this (Or.inr e))
  refine step.copy_rot col' nd M.vertex (fun o ho o' ho' => bigon_cut_vertex col col' sh b step ho ho') _ _
    fun v' hv' => ?_
  obtain ⟨vlt,-⟩ : v' < M'.count ∧ M'.vertex v' = v' := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv'
  have oS := step.getD_mem v' vlt
  have Vrep : M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0) ∈ M.vertexReps :=
    col.vertex_mem_reps _ (mem_dartCrosswalk.mp oS).1
  generalize hV : M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0) = V at Vrep
  obtain ⟨bs,p,l,f⟩ := rot V Vrep
  have ndb : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have memb : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = V := fun i => by
    rw [p.mem_iff]; simp
  have binj : ∀ x ∈ bs, ∀ y ∈ bs, root x = root y → x = y := fun x hx y hy e =>
    rinj x ((memb x).mp hx).1 y ((memb y).mp hy).1 e
  have Fmem : ∀ i ∈ bs, M.rot (M.rot i) ∈ bs := fun i hi => by
    rw [← f i hi]; exact List.formPerm_apply_mem_of_mem hi
  -- the survivors of the class of `V`
  have target : ∀ i, i ∈ ((dartCrosswalk M.count (M.bigonErased d)).filter fun o => M.black o).filter
      (fun o => M.vertex o = V) ↔ i ∈ M.blackDarts ∧ M.vertex i = V ∧ i ≠ M.bigonP d ∧ i ≠ M.bigonQ d := by
    intro i
    rw [List.mem_filter,surv,List.mem_filter]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq]
    tauto
  have tnd : (((dartCrosswalk M.count (M.bigonErased d)).filter fun o => M.black o).filter
      (fun o => M.vertex o = V)).Nodup := (nd.filter _).filter _
  have inS : ∀ i, i ∈ M.blackDarts → i ≠ M.bigonP d → i ≠ M.bigonQ d →
      i ∈ dartCrosswalk M.count (M.bigonErased d) := by
    intro i hi h₁ h₂
    have := (List.mem_filter.mp (by rw [surv]; exact List.mem_filter.mpr ⟨hi,by simp [h₁,h₂]⟩ :
      i ∈ (dartCrosswalk M.count (M.bigonErased d)).filter fun o => M.black o)).1
    exact this
  have back : ∀ L : List ℕ, (∀ o ∈ L, o ∈ dartCrosswalk M.count (M.bigonErased d)) →
      (L.map (dartCrosswalk M.count (M.bigonErased d)).idxOf).map
        (fun k => root ((dartCrosswalk M.count (M.bigonErased d)).getD k 0)) = L.map root := by
    intro L hL
    rw [List.map_map]
    exact List.map_congr_left fun o ho => by simp only [Function.comp_apply,getD_idxOf (hL o ho)]
  have rot2 : ∀ o ∈ bs, o ≠ M.bigonP d → o ≠ M.bigonQ d →
      M.bigonSplice d (M.rot (M.bigonSplice d (M.rot o))) = M.bigonSplice d (M.rot (M.rot o)) := by
    intro o ho _ _
    obtain ⟨oB,-⟩ := (memb o).mp ho
    exact bigon_cut_rot2 col b ((M.mem_blackDarts o).mp oB).1 ((M.mem_blackDarts o).mp oB).2
  -- the three cases of the vertex: the endpoint of `pD`, the endpoint of `qD`, another vertex
  unfold legsW legsAt
  rw [hV]
  by_cases hx : V = M.vertex (M.bigonP d)
  · rw [ite_eq_left hx]
    have pIn : M.bigonP d ∈ bs := (memb _).mpr ⟨pB,hx.symm⟩
    have qOut : ∀ i ∈ bs, i ≠ M.bigonQ d := fun i hi e => vPQ (by rw [← hx,← (memb i).mp hi |>.2,e])
    have memL : ∀ i, i ∈ bs.erase (M.bigonP d) ↔ i ∈ bs ∧ i ≠ M.bigonP d := fun i => ndb.mem_erase_iff.trans and_comm
    refine ⟨bs.erase (M.bigonP d),(List.perm_ext_iff_of_nodup (ndb.erase _) tnd).mpr fun i => ?_,?_,fun o ho => ?_⟩
    · first | rw [memL,target,memb] | (rw [memL, target]; dsimp only; rw [memb])
      constructor
      · rintro ⟨⟨iB,iv⟩,ip⟩
        exact ⟨iB,iv,ip,qOut i ((memb i).mpr ⟨iB,iv⟩)⟩
      · rintro ⟨iB,iv,ip,-⟩
        exact ⟨⟨iB,iv⟩,ip⟩
    · rw [l,map_erase_injOn binj pIn,back]
      intro o ho
      obtain ⟨hb,hp⟩ := (memL o).mp ho
      exact inS o ((memb o).mp hb).1 hp (qOut o hb)
    · obtain ⟨hb,hp⟩ := (memL o).mp ho
      rw [rot2 o hb hp (qOut o hb),formPerm_erase_of_ne ndb pIn hb hp,f o hb,f _ pIn,spl]
      rw [ite_eq_right (qOut _ (Fmem o hb))]
  · rw [ite_eq_right hx]
    by_cases hy : V = M.vertex (M.bigonQ d)
    · rw [ite_eq_left hy]
      have qIn : M.bigonQ d ∈ bs := (memb _).mpr ⟨qB,hy.symm⟩
      have pOut : ∀ i ∈ bs, i ≠ M.bigonP d := fun i hi e => hx (by rw [← (memb i).mp hi |>.2,e])
      have memL : ∀ i, i ∈ bs.erase (M.bigonQ d) ↔ i ∈ bs ∧ i ≠ M.bigonQ d := fun i =>
        ndb.mem_erase_iff.trans and_comm
      refine ⟨bs.erase (M.bigonQ d),(List.perm_ext_iff_of_nodup (ndb.erase _) tnd).mpr fun i => ?_,?_,
        fun o ho => ?_⟩
      · first | rw [memL,target,memb] | (rw [memL, target]; dsimp only; rw [memb])
        constructor
        · rintro ⟨⟨iB,iv⟩,iq⟩
          exact ⟨iB,iv,pOut i ((memb i).mpr ⟨iB,iv⟩),iq⟩
        · rintro ⟨iB,iv,-,iq⟩
          exact ⟨⟨iB,iv⟩,iq⟩
      · rw [l,map_erase_injOn binj qIn,back]
        intro o ho
        obtain ⟨hb,hq⟩ := (memL o).mp ho
        exact inS o ((memb o).mp hb).1 (pOut o hb) hq
      · obtain ⟨hb,hq⟩ := (memL o).mp ho
        rw [rot2 o hb (pOut o hb) hq,formPerm_erase_of_ne ndb qIn hb hq,f o hb,f _ qIn,spl]
        rw [ite_eq_right (pOut _ (Fmem o hb))]
    · rw [ite_eq_right hy]
      have pOut : ∀ i ∈ bs, i ≠ M.bigonP d := fun i hi e => hx (by rw [← (memb i).mp hi |>.2,e])
      have qOut : ∀ i ∈ bs, i ≠ M.bigonQ d := fun i hi e => hy (by rw [← (memb i).mp hi |>.2,e])
      refine ⟨bs,(List.perm_ext_iff_of_nodup ndb tnd).mpr fun i => ?_,?_,fun o ho => ?_⟩
      · first | rw [target,memb] | (rw [target]; dsimp only; rw [memb])
        constructor
        · rintro ⟨iB,iv⟩
          exact ⟨iB,iv,pOut i ((memb i).mpr ⟨iB,iv⟩),qOut i ((memb i).mpr ⟨iB,iv⟩)⟩
        · rintro ⟨iB,iv,-,-⟩
          exact ⟨iB,iv⟩
      · rw [l,back]
        intro o ho
        exact inS o ((memb o).mp ho).1 (pOut o ho) (qOut o ho)
      · rw [rot2 o ho (pOut o ho) (qOut o ho),f o ho,spl,ite_eq_right (pOut _ (Fmem o ho)),ite_eq_right (qOut _ (Fmem o ho))]

end SymPlGH.Record.Direct
