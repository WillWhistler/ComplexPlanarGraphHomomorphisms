module

public import SymPlGH.Even.Direct.Cut.CutDarts

/-!
# The vertices of the live map after a degree-two cut, listed

See Section 14. The vertices after a degree-two cut, each read through
the class of a surviving dart at it, are the merged vertex of `x` and `x'` and every vertex away from the
cut, each once (`cut_reps`). This lists the COPY nodes of a written state after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- A surviving dart never lies at the erased vertex. -/
theorem survivor_vertex {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) {o : ℕ}
    (ho : o ∈ dartCrosswalk M.count (M.vertexErased d)) : M.vertex o ≠ M.vertex d := by
  intro v
  obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp ho
  obtain ⟨n,hn⟩ := col.reach_of_vertex d o z.lt olt v.symm
  rcases Coloured.orbit_two d z.rotRot n with e | e <;> rw [e] at hn <;> subst hn <;>
    exact oe (by simp [vertexErased])

/-- **The vertices after a degree-two cut** (Section 14): read through the classes of surviving darts, the
vertex representatives after the cut are the merged vertex (the class of the mate of `d`) and the vertices
away from the cut. -/
theorem cut_reps {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.vertexReps.map fun v' => M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0)).Perm
      (M.vertex (M.pair d) :: M.vertexReps.filter fun v =>
        decide (v ∉ [M.vertex d,M.vertex (M.pair d),M.vertex (M.pair (M.rot d))])) := by
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  obtain ⟨alt,blt,vab,vda,vdb⟩ := z.mates col
  have nd : S.Nodup := dartCrosswalk_nodup _ _
  have repsLt : ∀ v ∈ M'.vertexReps, v < M'.count ∧ M'.vertex v = v := by
    intro v hv
    simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hv
    exact hv
  have σS : ∀ v, v < M'.count → S.getD v 0 ∈ S := fun v hv => step.getD_mem v hv
  have back : ∀ v, v < M'.count → S.idxOf (S.getD v 0) = v := fun v hv => step.idxOf_getD nd v hv
  have rotLt : ∀ t, t < M.count → M.rot t < M.count := col.rotLt
  have vRot : ∀ t, t < M.count → M.vertex (M.rot t) = M.vertex t := fun t ht => col.vertex_rot t ht
  have classAt : ∀ t, M.vertex t = M.vertex (M.pair d) ∨ M.vertex t = M.vertex (M.pair (M.rot d)) →
      M.cutClass d t = M.vertex (M.pair d) := by
    intro t ht
    unfold cutClass
    rcases ht with h | h
    · rw [h]; simp [vab]
    · exact ite_eq_left_iff.mpr (fun hn => absurd h hn)
  have classAway : ∀ t, M.vertex t ≠ M.vertex (M.pair (M.rot d)) → M.cutClass d t = M.vertex t := fun t h =>
    ite_eq_right_iff.mpr (fun h' => absurd h' h)
  -- the dart after the mate of `d` survives
  have raS : M.rot (M.pair d) ∈ S := by
    refine mem_dartCrosswalk.mpr ⟨rotLt _ alt,fun e => ?_⟩
    simp only [vertexErased,List.mem_cons,List.not_mem_nil,or_false] at e
    have v := vRot _ alt
    rcases e with e | e | e | e <;> rw [e] at v
    · exact vda v
    · rw [vRot d z.lt] at v; exact vda v
    · exact col.rot_ne _ alt e
    · exact vab v.symm
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun c => ?_
  · refine List.Nodup.map_on (fun v₁ h₁ v₂ h₂ e => ?_) M'.vertexReps_nodup
    obtain ⟨l₁,r₁⟩ := repsLt v₁ h₁
    obtain ⟨l₂,r₂⟩ := repsLt v₂ h₂
    have := (cut_vertex col col' z step (σS v₁ l₁) (σS v₂ l₂)).mpr e
    rw [back v₁ l₁,back v₂ l₂,r₁,r₂] at this
    exact this
  · refine List.nodup_cons.mpr ⟨fun h => ?_,M.vertexReps_nodup.filter _⟩
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact h.2.2.1 trivial
  · constructor
    · intro hc
      obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hc
      obtain ⟨l',_⟩ := repsLt v' hv'
      set o := S.getD v' 0
      have oS := σS v' l'
      have olt := (mem_dartCrosswalk.mp oS).1
      by_cases m : M.vertex o = M.vertex (M.pair d) ∨ M.vertex o = M.vertex (M.pair (M.rot d))
      · rw [classAt o m]; exact List.mem_cons_self
      · rw [not_or] at m
        rw [classAway o m.2]
        refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨col.vertex_mem_reps o olt,?_⟩)
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq]
        exact ⟨survivor_vertex col z oS,m.1,m.2⟩
    · intro hc
      -- a surviving dart of the class
      have pick : ∃ o ∈ S, M.cutClass d o = c := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨_,raS,classAt _ (Or.inl (vRot _ alt))⟩
        · obtain ⟨hcR,hcn⟩ := List.mem_filter.mp hc
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hcn
          simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hcR
          refine ⟨c,mem_dartCrosswalk.mpr ⟨hcR.1,fun e => ?_⟩,by rw [classAway c (by rw [hcR.2]; exact hcn.2.2),hcR.2]⟩
          simp only [vertexErased,List.mem_cons,List.not_mem_nil,or_false] at e
          rcases e with e | e | e | e
          · exact hcn.1 (by rw [← hcR.2,e])
          · exact hcn.1 (by rw [← hcR.2,e,vRot d z.lt])
          · exact hcn.2.1 (by rw [← hcR.2,e])
          · exact hcn.2.2 (by rw [← hcR.2,e])
      obtain ⟨o,oS,hoc⟩ := pick
      have il := List.idxOf_lt_length_of_mem oS
      rw [← step.count] at il
      set v' := M'.vertex (S.idxOf o)
      have vl : v' < M'.count := col'.vertex_lt _ il
      refine List.mem_map.mpr ⟨v',col'.vertex_mem_reps _ il,?_⟩
      rw [← hoc]
      refine (cut_vertex col col' z step (σS v' vl) oS).mp ?_
      rw [back v' vl]
      exact col'.vertex_vertex _ il

end SymPlGH.Record.Direct
