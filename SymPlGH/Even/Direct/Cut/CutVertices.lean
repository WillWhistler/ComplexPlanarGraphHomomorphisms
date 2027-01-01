module

public import SymPlGH.Even.Direct.Degree.DegreeTwoShape

/-!
# The vertices of the live map after a degree-two cut

See Lemma 14.8: the core loses the two edges xz, zx' and the vertex z,
the vertices x, x' are identified, and the cyclic stars at x and x' are spliced at the two deleted slots. The live
map after the cut keeps the darts outside the four darts of the two edges, renumbered in their order,
with the spliced rotation. Two surviving darts lie at one vertex after the cut exactly when they lay at
one vertex before, or both lay at `x` or `x'` (`cut_vertex`): the rotation orbits of the darts away from
the cut are unchanged, and the orbits of `x` and `x'` are joined through the two splices.

* `Coloured.vertex_eq_iff`, `Coloured.rot_surj`, `LiveMap.cutClass`, `cut_vertex`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source

namespace LiveMap

variable {M : LiveMap}

/-- Two darts lie at one vertex exactly when a power of the rotation sends the first to the second. -/
theorem Coloured.vertex_eq_iff (h : M.Coloured) (a b : ℕ) (ha : a < M.count) (hb : b < M.count) :
    M.vertex a = M.vertex b ↔ ∃ n, M.rot^[n] a = b :=
  ⟨h.reach_of_vertex a b ha hb,fun ⟨n,hn⟩ => by rw [← hn,h.vertex_iterate a ha n]⟩

/-- Every dart is the rotation successor of a dart. -/
theorem Coloured.rot_surj (h : M.Coloured) (i : ℕ) (hi : i < M.count) : ∃ p < M.count, M.rot p = i := by
  obtain ⟨p,hp,e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range M.count) (t := Finset.range M.count)
    (fun a _ => M.rot a) (fun a ha => Finset.mem_range.mpr (h.rotLt _ (Finset.mem_range.mp ha)))
    (fun a₁ a₂ h₁ h₂ e => h.rotInj _ (Finset.mem_range.mp h₁) _ (Finset.mem_range.mp h₂) e) (le_refl _) i
    (Finset.mem_range.mpr hi)
  exact ⟨p,Finset.mem_range.mp hp,e.symm⟩

/-- The class of a dart after a degree-two cut at `d`: its vertex, with the vertex of the mate of `rot d`
identified with the vertex of the mate of `d`. -/
def cutClass (M : LiveMap) (d o : ℕ) : ℕ :=
  if M.vertex o = M.vertex (M.pair (M.rot d)) then M.vertex (M.pair d) else M.vertex o

/-- The vertex splice fixes darts other than the pair of `d` and of its rotation. -/
theorem vertexSplice_of_ne (M : LiveMap) (d t : ℕ) (ha : t ≠ M.pair d) (hb : t ≠ M.pair (M.rot d)) :
    M.vertexSplice d t = t := by
  simp [vertexSplice,ha,hb]

/-- The facts about the two mates of a degree-two vertex used by the cut. -/
theorem DegreeTwoAt.mates (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    M.pair d < M.count ∧ M.pair (M.rot d) < M.count ∧
      M.vertex (M.pair d) ≠ M.vertex (M.pair (M.rot d)) ∧
      M.vertex d ≠ M.vertex (M.pair d) ∧ M.vertex d ≠ M.vertex (M.pair (M.rot d)) := by
  have rlt := h.rotLt d z.lt
  have alt := h.pairLt d z.lt
  have blt := h.pairLt _ rlt
  have vface : ∀ i, i < M.count → M.vertex (M.face i) = M.vertex (M.pair i) := fun i hi =>
    h.vertex_rot _ (h.pairLt i hi)
  have verts := z.vertices h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at verts
  obtain ⟨⟨v1,v2⟩,v3⟩ := verts
  unfold degreeTwoBlack at v1 v2 v3
  cases hbd : M.black d <;> simp only [hbd,Bool.false_eq_true,↓reduceIte] at v1 v2 v3
  · rw [z.rotRot] at v1 v3
    rw [vface _ rlt] at v2 v3
    rw [h.vertex_rot d z.lt] at v1 v2
    exact ⟨alt,blt,v3,v1,v2⟩
  · rw [vface _ z.lt] at v2 v3
    exact ⟨alt,blt,fun e => v3 e.symm,v2,v1⟩

end LiveMap

open SymPlGH.Record.Direct.LiveMap

/-- **The vertices after a degree-two cut** (Section 14): two surviving darts lie at one vertex of the live map
after the cut exactly when their classes agree: the vertices away from the cut are kept, and the two
neighbours of the erased vertex are identified. -/
theorem cut_vertex {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {o o' : ℕ} (ho : o ∈ dartCrosswalk M.count (M.vertexErased d)) (ho' : o' ∈ dartCrosswalk M.count (M.vertexErased d)) :
    M'.vertex ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
        M'.vertex ((dartCrosswalk M.count (M.vertexErased d)).idxOf o') ↔
      M.cutClass d o = M.cutClass d o' := by
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set φ : ℕ → ℕ := fun o => M.vertexSplice d (M.rot o) with hφ
  obtain ⟨alt,blt,vab,vda,vdb⟩ := z.mates col
  have hab' : M.pair (M.rot d) ≠ M.pair d := fun e => vab (by rw [e])
  set a := M.pair d with ha
  set b := M.pair (M.rot d) with hb
  have rlt := col.rotLt d z.lt
  have memS : ∀ t, t ∈ S ↔ t < M.count ∧ t ∉ M.vertexErased d := fun t => mem_dartCrosswalk
  have erasedMem : ∀ t, t ∈ M.vertexErased d ↔ t = d ∨ t = M.rot d ∨ t = a ∨ t = b := by
    intro t; simp [vertexErased,ha,hb]
  have ltS : ∀ t ∈ S, t < M.count := fun t ht => ((memS t).mp ht).1
  have idxLt : ∀ t ∈ S, S.idxOf t < M'.count := fun t ht => by
    rw [step.count]; exact List.idxOf_lt_length_of_mem ht
  have back : ∀ t ∈ S, S.getD (S.idxOf t) 0 = t := fun t ht => getD_idxOf ht
  have idxInj : ∀ t ∈ S, ∀ t' ∈ S, S.idxOf t = S.idxOf t' → t = t' := fun t ht t' ht' e => by
    rw [← back t ht,← back t' ht',e]
  -- the spliced rotation on the survivors
  have rotStep : ∀ t ∈ S, M'.rot (S.idxOf t) = S.idxOf (φ t) := fun t ht => by
    rw [step.rot _ (idxLt t ht),back t ht]
  have φS : ∀ t ∈ S, φ t ∈ S := fun t ht => by
    have := col'.rotLt _ (idxLt t ht)
    rw [rotStep t ht,step.count] at this
    exact List.idxOf_lt_length_iff.mp this
  have iter : ∀ n, ∀ t ∈ S, φ^[n] t ∈ S ∧ M'.rot^[n] (S.idxOf t) = S.idxOf (φ^[n] t) := by
    intro n
    induction n with
    | zero => intro t ht; exact ⟨ht,rfl⟩
    | succ n ih =>
        intro t ht
        obtain ⟨m,e⟩ := ih t ht
        refine ⟨by rw [Function.iterate_succ_apply']; exact φS _ m,?_⟩
        rw [Function.iterate_succ_apply',e,rotStep _ m,Function.iterate_succ_apply']
  have reach' : ∀ t ∈ S, ∀ t' ∈ S, (M'.vertex (S.idxOf t) = M'.vertex (S.idxOf t') ↔ ∃ n, φ^[n] t = t') := by
    intro t ht t' ht'
    rw [col'.vertex_eq_iff _ _ (idxLt t ht) (idxLt t' ht')]
    constructor
    · rintro ⟨n,hn⟩
      rw [(iter n t ht).2] at hn
      exact ⟨n,idxInj _ (iter n t ht).1 t' ht' hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,by rw [(iter n t ht).2,hn]⟩
  -- the class is kept by the spliced rotation
  have vRot : ∀ t, t < M.count → M.vertex (M.rot t) = M.vertex t := fun t ht => col.vertex_rot t ht
  have classStep : ∀ t ∈ S, M.cutClass d (φ t) = M.cutClass d t := by
    intro t ht
    have tlt := ltS t ht
    by_cases e₁ : M.rot t = a
    · have hφt : φ t = M.rot b := by
        show M.vertexSplice d (M.rot t) = _
        rw [e₁]; unfold vertexSplice; simp [ha,hb]
      have vt : M.vertex t = M.vertex a := by rw [← vRot t tlt,e₁]
      rw [hφt]
      unfold cutClass
      rw [vRot b blt,vt]
      simp [ha,hb,vab]
    · by_cases e₂ : M.rot t = b
      · have hφt : φ t = M.rot a := by
          show M.vertexSplice d (M.rot t) = _
          rw [e₂]; unfold vertexSplice; simp [ha,hb]; exact fun e => absurd e hab'
        have vt : M.vertex t = M.vertex b := by rw [← vRot t tlt,e₂]
        rw [hφt]
        unfold cutClass
        rw [vRot a alt,vt]
        simp [ha,hb,vab]
      · have hφt : φ t = M.rot t := vertexSplice_of_ne M d _ e₁ e₂
        rw [hφt]
        unfold cutClass
        rw [vRot t tlt]
  have classIter : ∀ n, ∀ t ∈ S, M.cutClass d (φ^[n] t) = M.cutClass d t := by
    intro n
    induction n with
    | zero => intro t _; rfl
    | succ n ih =>
        intro t ht
        rw [Function.iterate_succ_apply',classStep _ (iter n t ht).1,ih t ht]
  -- darts away from the cut keep their orbits
  have away : ∀ t ∈ S, M.vertex t ≠ M.vertex a → M.vertex t ≠ M.vertex b → ∀ n, φ^[n] t = M.rot^[n] t := by
    intro t ht va vb n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
        have v : M.vertex (M.rot (M.rot^[n] t)) = M.vertex t := by
          rw [← Function.iterate_succ_apply' M.rot]; exact col.vertex_iterate t (ltS t ht) _
        exact vertexSplice_of_ne M d _ (fun e => va (by rw [← v,e])) (fun e => vb (by rw [← v,e]))
  -- the darts at a neighbour reach the dart before its mate
  have toPred : ∀ c c', (c = a ∧ c' = b) ∨ (c = b ∧ c' = a) → ∀ pc, pc < M.count → M.rot pc = c →
      ∀ t ∈ S, M.vertex t = M.vertex c → ∃ n, φ^[n] t = pc := by
    intro c c' hc pc pclt hpc t ht vt
    have clt : c < M.count := by rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
    have vcc' : M.vertex c ≠ M.vertex c' := by
      rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact vab
      · exact fun e => vab e.symm
    have tc : t ≠ c := by
      intro e; rw [e] at ht
      exact ((memS c).mp ht).2 ((erasedMem c).mpr (by rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp))
    have ex : ∃ n, M.rot^[n] t = c := (col.vertex_eq_iff t c (ltS t ht) clt).mp vt
    classical
    set m := Nat.find ex with hm
    have hmspec : M.rot^[m] t = c := Nat.find_spec ex
    have m0 : m ≠ 0 := fun e => tc (by rw [e] at hmspec; exact hmspec)
    have eqUpTo : ∀ j, j < m → φ^[j] t = M.rot^[j] t := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
          intro hj
          rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
          have ne₁ : M.rot (M.rot^[j] t) ≠ c := by
            rw [← Function.iterate_succ_apply' M.rot]; exact Nat.find_min ex hj
          have v : M.vertex (M.rot (M.rot^[j] t)) = M.vertex c := by
            rw [← Function.iterate_succ_apply' M.rot,col.vertex_iterate t (ltS t ht)]; exact vt
          have ne₂ : M.rot (M.rot^[j] t) ≠ c' := fun e => vcc' (by rw [← v,e])
          rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact vertexSplice_of_ne M d _ ne₁ ne₂
          · exact vertexSplice_of_ne M d _ ne₂ ne₁
    refine ⟨m - 1,?_⟩
    rw [eqUpTo (m - 1) (by omega)]
    apply col.rotInj _ (col.iterate_lt t (ltS t ht) _) _ pclt
    rw [hpc,← Function.iterate_succ_apply' M.rot,show (m - 1).succ = m by omega,hmspec]
  obtain ⟨pa,palt,hpa⟩ := col.rot_surj a alt
  obtain ⟨pb,pblt,hpb⟩ := col.rot_surj b blt
  -- the darts before the mates and after them survive
  have survive : ∀ t, t < M.count → M.vertex t = M.vertex a ∨ M.vertex t = M.vertex b → t ≠ a → t ≠ b → t ∈ S := by
    intro t tlt vt ta tb
    refine (memS t).mpr ⟨tlt,fun e => ?_⟩
    rcases (erasedMem t).mp e with rfl | rfl | rfl | rfl
    · rcases vt with v | v
      · exact vda v
      · exact vdb v
    · rw [vRot _ z.lt] at vt
      rcases vt with v | v
      · exact vda v
      · exact vdb v
    · exact ta rfl
    · exact tb rfl
  have pana : pa ≠ a := fun e => col.rot_ne pa palt (by rw [hpa,e])
  have vpa : M.vertex pa = M.vertex a := by rw [← vRot pa palt,hpa]
  have vpb : M.vertex pb = M.vertex b := by rw [← vRot pb pblt,hpb]
  have pbnb : pb ≠ b := fun e => col.rot_ne pb pblt (by rw [hpb,e])
  have panb : pa ≠ b := fun e => vab (by rw [← vpa,e])
  have pbna : pb ≠ a := fun e => vab (by rw [← vpb,e])
  have paS : pa ∈ S := survive pa palt (Or.inl vpa) pana panb
  have pbS : pb ∈ S := survive pb pblt (Or.inr vpb) pbna pbnb
  have raS : M.rot a ∈ S := survive _ (col.rotLt a alt) (Or.inl (vRot a alt))
    (col.rot_ne a alt) (fun e => vab (by rw [← vRot a alt,e]))
  have rbS : M.rot b ∈ S := survive _ (col.rotLt b blt) (Or.inr (vRot b blt))
    (fun e => vab (by rw [← vRot b blt,e])) (col.rot_ne b blt)
  have φpa : φ pa = M.rot b := by
    show M.vertexSplice d (M.rot pa) = _
    rw [hpa]; unfold vertexSplice; simp [ha,hb]
  have φpb : φ pb = M.rot a := by
    show M.vertexSplice d (M.rot pb) = _
    rw [hpb]; unfold vertexSplice; simp [ha,hb]; exact fun e => absurd e hab'
  have classMerged : ∀ t, (M.vertex t = M.vertex a ∨ M.vertex t = M.vertex b) → M.cutClass d t = M.vertex a := by
    intro t ht
    unfold cutClass
    rcases ht with h | h
    · rw [h]; simp [ha,hb,vab]
    · exact ite_eq_left_iff.mpr (fun hn => absurd h hn)
  have classAway : ∀ t, M.vertex t ≠ M.vertex a → M.vertex t ≠ M.vertex b → M.cutClass d t = M.vertex t := by
    intro t h₁ h₂; unfold cutClass; exact ite_eq_right_iff.mpr (fun h => absurd h h₂)
  have reachP : ∀ t ∈ S, (M.vertex t = M.vertex a ∨ M.vertex t = M.vertex b) →
      M'.vertex (S.idxOf t) = M'.vertex (S.idxOf pa) := by
    intro t ht vt
    refine (reach' t ht pa paS).mpr ?_
    rcases vt with v | v
    · exact toPred a b (Or.inl ⟨rfl,rfl⟩) pa palt hpa t ht v
    · obtain ⟨n,hn⟩ := toPred b a (Or.inr ⟨rfl,rfl⟩) pb pblt hpb t ht v
      obtain ⟨n',hn'⟩ := toPred a b (Or.inl ⟨rfl,rfl⟩) pa palt hpa (M.rot a) raS (vRot a alt)
      refine ⟨n' + (1 + n),?_⟩
      rw [Function.iterate_add_apply,Function.iterate_add_apply,hn,Function.iterate_one,φpb,hn']
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (reach' o ho o' ho').mp h
    rw [← hn,classIter n o ho]
  · intro hc
    by_cases mo : M.vertex o = M.vertex a ∨ M.vertex o = M.vertex b
    · have mo' : M.vertex o' = M.vertex a ∨ M.vertex o' = M.vertex b := by
        by_contra n'
        rw [not_or] at n'
        rw [classMerged o mo,classAway o' n'.1 n'.2] at hc
        exact n'.1 hc.symm
      rw [reachP o ho mo,reachP o' ho' mo']
    · rw [not_or] at mo
      have mo' : ¬(M.vertex o' = M.vertex a ∨ M.vertex o' = M.vertex b) := by
        intro m'
        rw [classAway o mo.1 mo.2,classMerged o' m'] at hc
        exact mo.1 hc
      rw [not_or] at mo'
      rw [classAway o mo.1 mo.2,classAway o' mo'.1 mo'.2] at hc
      obtain ⟨n,hn⟩ := (col.vertex_eq_iff o o' (ltS o ho) (ltS o' ho')).mp hc
      exact (reach' o ho o' ho').mpr ⟨n,by rw [away o ho mo.1 mo.2 n,hn]⟩

end SymPlGH.Record.Direct
