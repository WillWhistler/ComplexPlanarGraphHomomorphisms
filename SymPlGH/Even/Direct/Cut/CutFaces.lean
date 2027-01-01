module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBData

/-!
# The faces of the live map after a degree-two cut

See Section 14. After the cut at a degree-two vertex `z`, a face of the live map
loses the erased darts and keeps the order of the others: the dart before the white mate `pair dz` of `z` is followed
by `rot dx` (`face_after_white`), the dart before `dx` by `dx'` (`DegreeTwoAt.face_after`), and every other surviving
dart keeps its face successor (`cut_face`). So two surviving darts on one face before the cut lie on one face after it
(`cut_sameFace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- The splice of a degree-two cut sends the white mate `pair dz` of `z` to `rot dx`. -/
theorem splice_pairDz {M : LiveMap} (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    M.vertexSplice d (M.pair (M.degreeTwoBlack d)) = M.rot (M.pair (M.rot (M.degreeTwoBlack d))) := by
  have rlt := h.rotLt d z.lt
  have mates : M.pair d ≠ M.pair (M.rot d) := by
    intro e
    have := congrArg M.pair e
    rw [h.pairPair d z.lt,h.pairPair _ rlt] at this
    exact h.rot_ne d z.lt this.symm
  unfold degreeTwoBlack vertexSplice
  cases hb : M.black d
  · simp only [Bool.false_eq_true,↓reduceIte,z.rotRot,Ne.symm mates]
  · simp only [↓reduceIte]

/-- **The dart before the white mate of `z` gets `rot dx` as its face successor** (Section 14). -/
theorem face_after_white {M M' : LiveMap} (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (p : ℕ) (hp : p < M.count) (pOut : p ∉ M.vertexErased d) (face : M.face p = M.pair (M.degreeTwoBlack d)) :
    M'.face ((dartCrosswalk M.count (M.vertexErased d)).idxOf p) =
      (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.rot (M.pair (M.rot (M.degreeTwoBlack d)))) := by
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  have pS : p ∈ S := mem_dartCrosswalk.mpr ⟨hp,pOut⟩
  have plt := h.pairLt p hp
  have pairOut : M.pair p ∉ M.vertexErased d := by
    intro e
    simp only [LiveMap.vertexErased,List.mem_cons,List.not_mem_nil,or_false] at e pOut
    have rlt := h.rotLt d z.lt
    rcases e with e | e | e | e
    · exact pOut (Or.inr (Or.inr (Or.inl (by rw [← e,h.pairPair p hp]))))
    · exact pOut (Or.inr (Or.inr (Or.inr (by rw [← e,h.pairPair p hp]))))
    · exact pOut (Or.inl (by rw [← h.pairPair p hp,e,h.pairPair d z.lt]))
    · exact pOut (Or.inr (Or.inl (by rw [← h.pairPair p hp,e,h.pairPair _ rlt])))
  have qS : M.pair p ∈ S := mem_dartCrosswalk.mpr ⟨plt,pairOut⟩
  have klt : S.idxOf p < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem pS
  have qlt : S.idxOf (M.pair p) < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem qS
  unfold LiveMap.face
  rw [step.pair _ klt,getD_idxOf pS,step.rot _ qlt,getD_idxOf qS]
  show S.idxOf (M.vertexSplice d (M.face p)) = _
  rw [face,splice_pairDz h z]

/-- The four erased darts of a degree-two cut, read from `dz`. -/
theorem mem_vertexErased_degreeTwo {M : LiveMap} {d : ℕ} (z : M.DegreeTwoAt d) (t : ℕ) :
    t ∈ M.vertexErased d ↔ t = M.degreeTwoBlack d ∨ t = M.rot (M.degreeTwoBlack d) ∨
      t = M.pair (M.degreeTwoBlack d) ∨ t = M.pair (M.rot (M.degreeTwoBlack d)) := by
  unfold degreeTwoBlack vertexErased
  cases M.black d
  · simp [z.rotRot]; tauto
  · simp [z.rotRot]

/-- **Faces survive a degree-two cut** (Section 14): two surviving darts on one face before the cut lie on one face
after it. -/
theorem cut_sameFace {M M' : LiveMap} (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {b : ℕ} (hb : b ∉ M.vertexErased d) :
    ∀ (n a : ℕ), a < M.count → a ∉ M.vertexErased d → M.face^[n] a = b →
      M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf a)
        ((dartCrosswalk M.count (M.vertexErased d)).idxOf b) := by
  obtain ⟨dzlt,dzb,rr,facedx,dxb,dx'b,dxE,dx'E,dx'lt⟩ := z.facts h
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  have er := mem_vertexErased_degreeTwo z
  have rzlt := h.rotLt dz dzlt
  have dxlt : dx < M.count := h.pairLt _ rzlt
  have rdxlt : M.rot dx < M.count := h.rotLt _ dxlt
  have pzlt := h.pairLt dz dzlt
  have verts := z.vertices h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at verts
  obtain ⟨⟨vzx,vzx'⟩,vxx'⟩ := verts
  have vface : M.vertex (M.face dz) = M.vertex (M.pair dz) := h.vertex_rot _ pzlt
  have rdxE : M.rot dx ∉ M.vertexErased d := by
    rw [er]
    have vr : M.vertex (M.rot dx) = M.vertex dx := h.vertex_rot _ dxlt
    have vrz : M.vertex (M.rot dz) = M.vertex dz := h.vertex_rot _ dzlt
    rintro (e | e | e | e)
    · exact vzx (by rw [← vr,e])
    · exact vzx ((vrz.symm.trans (congrArg M.vertex e.symm)).trans vr)
    · exact vxx' (by rw [← vr,e,vface])
    · exact h.rot_ne _ dxlt e
  have faceInj : ∀ a c, a < M.count → c < M.count → M.face a = M.face c → a = c := by
    intro a c ha hc e
    have := h.rotInj _ (h.pairLt a ha) _ (h.pairLt c hc) e
    rw [← h.pairPair a ha,this,h.pairPair c hc]
  have facePz : M.face (M.pair dz) = M.rot dz := by simp only [LiveMap.face]; rw [h.pairPair _ dzlt]
  have faceRz : M.face (M.rot dz) = M.rot dx := rfl
  -- the successor of a surviving dart after the cut
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a alt aE hab
    cases n with
    | zero => exact ⟨0,by simp only [Function.iterate_zero,id] at hab ⊢; rw [hab]⟩
    | succ n =>
      rw [Function.iterate_succ_apply] at hab
      have flt : M.face a < M.count := h.rotLt _ (h.pairLt a alt)
      by_cases fE : M.face a ∈ M.vertexErased d
      · rcases (er _).mp fE with e | e | e | e
        · exact absurd ((er a).mpr (Or.inr (Or.inr (Or.inr (faceInj a dx alt dxlt (by rw [e,facedx]))))))
            aE
        · exact absurd ((er a).mpr (Or.inr (Or.inr (Or.inl (faceInj a _ alt pzlt (by rw [e,facePz])))))) aE
        · -- the white mate of `z`
          have fa := face_after_white h z step a alt aE e
          rcases n with _ | _ | n
          · exact absurd (hab ▸ fE) hb
          · change M.face (M.face a) = b at hab
            rw [e,facePz] at hab
            exact absurd ((er b).mpr (Or.inr (Or.inl hab.symm))) hb
          · rw [e,Function.iterate_succ_apply,Function.iterate_succ_apply,facePz,faceRz] at hab
            obtain ⟨m,hm⟩ := ih n (by omega) _ rdxlt rdxE hab
            exact ⟨m+1,by rw [Function.iterate_succ_apply,fa,hm]⟩
        · -- `dx`
          have fa := LiveMap.DegreeTwoAt.face_after h z step a alt aE e
          rcases n with _ | _ | n
          · exact absurd (hab ▸ fE) hb
          · change M.face (M.face a) = b at hab
            rw [e,facedx] at hab
            exact absurd ((er b).mpr (Or.inl hab.symm)) hb
          · rw [e,Function.iterate_succ_apply,Function.iterate_succ_apply,facedx] at hab
            obtain ⟨m,hm⟩ := ih n (by omega) _ dx'lt dx'E hab
            exact ⟨m+1,by rw [Function.iterate_succ_apply,fa,hm]⟩
      · have aS : a ∈ S := mem_dartCrosswalk.mpr ⟨alt,aE⟩
        have fa : M.face a ≠ M.pair d := fun e => fE (by rw [e]; simp [vertexErased])
        have fb : M.face a ≠ M.pair (M.rot d) := fun e => fE (by rw [e]; simp [vertexErased])
        have cf := cut_face h z step aS fa fb
        obtain ⟨m,hm⟩ := ih n (by omega) _ flt fE hab
        exact ⟨m+1,by rw [Function.iterate_succ_apply,cf,hm]⟩

/-! ## Faces as an equivalence -/

/-- Iterating the face map in a coloured map stays among the darts. -/
theorem LiveMap.Coloured.face_iterate_lt {M : LiveMap} (h : M.Coloured) (i : ℕ) (hi : i < M.count) :
    ∀ k, M.face^[k] i < M.count
  | 0 => hi
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact h.rotLt _ (h.pairLt _ (LiveMap.Coloured.face_iterate_lt h i hi k))

/-- In a coloured map the face map is injective on the darts below the dart count. -/
theorem LiveMap.Coloured.faceInj {M : LiveMap} (h : M.Coloured) (a c : ℕ) (ha : a < M.count) (hc : c < M.count)
    (e : M.face a = M.face c) : a = c := by
  have := h.rotInj _ (h.pairLt a ha) _ (h.pairLt c hc) e
  rw [← h.pairPair a ha,this,h.pairPair c hc]

/-- Every face orbit is a cycle. -/
theorem LiveMap.Coloured.face_period {M : LiveMap} (h : M.Coloured) (i : ℕ) (hi : i < M.count) :
    ∃ p, 0 < p ∧ M.face^[p] i = i := by
  have maps : ∀ k ∈ Finset.range (M.count + 1), M.face^[k] i ∈ Finset.range M.count := fun k _ =>
    Finset.mem_range.mpr (h.face_iterate_lt i hi k)
  obtain ⟨a,ha,b,hb,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  have cancel : ∀ (a b : ℕ), a < b → M.face^[a] i = M.face^[b] i → M.face^[b - a] i = i := by
    intro a b lt
    induction a generalizing b with
    | zero => intro e; simpa using e.symm
    | succ a ih =>
        intro e
        obtain ⟨c,rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1,by omega⟩
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
        have := h.faceInj _ _ (h.face_iterate_lt i hi a) (h.face_iterate_lt i hi c) e
        have := ih c (by omega) this
        rwa [show c + 1 - (a + 1) = c - a by omega]
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact ⟨b - a,by omega,cancel a b lt eq⟩
  · exact ⟨a - b,by omega,cancel b a lt eq.symm⟩

/-- Lying on the same face is transitive. -/
theorem LiveMap.SameFace.trans {M : LiveMap} {a b c : ℕ} (h₁ : M.SameFace a b) (h₂ : M.SameFace b c) :
    M.SameFace a c := by
  obtain ⟨n,hn⟩ := h₁
  obtain ⟨k,hk⟩ := h₂
  exact ⟨k + n,by rw [Function.iterate_add_apply,hn,hk]⟩

/-- In a coloured map lying on the same face is symmetric. -/
theorem LiveMap.SameFace.symm {M : LiveMap} (h : M.Coloured) {a b : ℕ} (ha : a < M.count) (hab : M.SameFace a b) :
    M.SameFace b a := by
  obtain ⟨n,hn⟩ := hab
  obtain ⟨p,pp,per⟩ := h.face_period a ha
  have pow : ∀ q, M.face^[p * q] a = a := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,Function.iterate_add_apply,per,ih]
  refine ⟨p * (n + 1) - n,?_⟩
  rw [← hn,← Function.iterate_add_apply]
  have : p * (n + 1) - n + n = p * (n + 1) := by
    have : n ≤ p * (n + 1) := le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ pp)
    omega
  rw [this,pow]

/-- Every dart lies on its own face. -/
theorem LiveMap.sameFace_refl (M : LiveMap) (a : ℕ) : M.SameFace a a := ⟨0,rfl⟩

/-- **Two surviving darts on one face lie on one face after the cut.** -/
theorem cut_sameFace' {M M' : LiveMap} (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {a b : ℕ} (alt : a < M.count) (aE : a ∉ M.vertexErased d) (bE : b ∉ M.vertexErased d) (hab : M.SameFace a b) :
    M'.SameFace ((dartCrosswalk M.count (M.vertexErased d)).idxOf a)
      ((dartCrosswalk M.count (M.vertexErased d)).idxOf b) := by
  obtain ⟨n,hn⟩ := hab
  exact cut_sameFace h z step bE n a alt aE hn

end SymPlGH.Record.Direct
