module

public import SymPlGH.Decision.Even.Open.CycleReturn
public import SymPlGH.Decision.Even.Open.CutBigon

/-!
# The record lists after BB and WB

Lemma 14.9 and Theorem 14.10 (the shaded bigon, the unshaded bigon with distinct hosts) and Section 14: at a
bigon `B = {d, facePerm S d}` with distinct opposite faces `O₁` (the face of `S.right d`) and `O₂` (the face of
`S.right (facePerm S d)`), the two edges of `B` are deleted. Listing each opposite face so that it ends with the far
dart of its bigon edge, `O₁ = L₁ ++ [S.right d]` and `O₂ = L₂ ++ [S.right (facePerm S d)]`, the merged face is listed
by `L₁ ++ L₂` (`BigonAt.cut_face_merged`). The vertices keep their lists, without the removed darts
(`BigonAt.cut_vertex_pull`), and so do the faces other than `B`, `O₁`, `O₂` (`BigonAt.cut_face_untouched`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {outer : D → Prop} {d : D}

namespace BigonAt

variable (C : S.CheckerboardColouring) (move : BigonAt S outer d)

/-- A surviving dart is none of the four removed darts. -/
theorem flag_keep (e : (move.cut C).Dart) :
    (move.cut C).flag e ≠ d ∧ (move.cut C).flag e ≠ facePerm S d ∧ (move.cut C).flag e ≠ S.right d ∧
      (move.cut C).flag e ≠ S.right (facePerm S d) :=
  (move.cut_flag_iff C _).mp ⟨e, rfl⟩

/-- A list holding a surviving dart pulls back to a nonempty list. -/
theorem pullList_ne_nil_of_keep {L : List D} {x : D} (hx : x ∈ L)
    (keep : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)) :
    pullList (move.cut C).flag L ≠ [] := by
  obtain ⟨e, he⟩ := (move.cut_flag_iff C x).mpr keep
  intro h
  exact (pullList_eq_nil_iff _).mp h x hx e he

/-- **Every vertex keeps a dart after BB or WB**: at each end of the bigon the rotation successor of its dart survives
(`BigonAt.keep_next`), the opposite faces being distinct. -/
theorem pullList_vertex_ne_nil {V : List D} (hV : IsCycleList S.left⁻¹ V) : pullList (move.cut C).flag V ≠ [] := by
  have up : ∀ {x}, x ∈ V → S.left x ∈ V := fun hx => by
    simpa using hV.inv_apply_mem hx
  obtain ⟨keepD, keep_e⟩ := keep_next C move
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil V hV.ne_nil
  by_cases keep : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)
  · exact move.pullList_ne_nil_of_keep C hx keep
  have removed : x = d ∨ x = facePerm S d ∨ x = S.right d ∨ x = S.right (facePerm S d) := by
    by_contra h
    push Not at h
    exact keep h
  have hLb : S.left (S.right (facePerm S d)) = d := move.1.second_to_first
  have : S.left d ∈ V ∨ S.left (facePerm S d) ∈ V := by
    rcases removed with h | h | h | h <;> rw [h] at hx
    · exact Or.inl (up hx)
    · exact Or.inr (up hx)
    · exact Or.inr (up (up hx))
    · have := up (up hx)
      rw [hLb] at this
      exact Or.inl this
  rcases this with h | h
  · exact move.pullList_ne_nil_of_keep C h keepD
  · exact move.pullList_ne_nil_of_keep C h keep_e

/-- **Every vertex keeps its list after BB or WB**, without the removed darts. -/
theorem cut_vertex_list {V : List D} (hV : IsCycleList S.left⁻¹ V) :
    IsCycleList (move.cut C).map.left⁻¹ (pullList (move.cut C).flag V) :=
  hV.pull_firstReturn (firstReturn_inv (move.cut_left_firstReturn C)) (move.pullList_vertex_ne_nil C hV)

/-- **A face other than the bigon and its two opposite faces keeps its list after BB or WB.** -/
theorem cut_face_untouched {F : List D} (hF : IsCycleList (facePerm S) F)
    (away : ∀ y ∈ F, y ≠ d ∧ y ≠ facePerm S d ∧ y ≠ S.right d ∧ y ≠ S.right (facePerm S d)) :
    IsCycleList (facePerm (move.cut C).map) (pullList (move.cut C).flag F) := by
  refine hF.pull_untouched (q := ((S.left * S.right) * swap (S.right d) d) * swap (S.right (facePerm S d))
    (facePerm S d)) ?_ (move.cut_face_firstReturn C) ?_
  · intro y hy
    have keep := away y hy
    change (S.left * S.right) (swap (S.right d) d (swap (S.right (facePerm S d)) (facePerm S d) y)) =
      facePerm S y
    rw [Equiv.swap_apply_of_ne_of_ne keep.2.2.2 keep.2.1, Equiv.swap_apply_of_ne_of_ne keep.2.2.1 keep.1]
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil F hF.ne_nil
    exact move.pullList_ne_nil_of_keep C hy (away y hy)

/-- **The merged face after BB or WB**: listing the two opposite faces as `L₁ ++ [S.right d]` and
`L₂ ++ [S.right (facePerm S d)]`, the merged face is listed by `L₁ ++ L₂`. -/
theorem cut_face_merged {L₁ L₂ : List D} (h₁ : IsCycleList (facePerm S) (L₁ ++ [S.right d]))
    (h₂ : IsCycleList (facePerm S) (L₂ ++ [S.right (facePerm S d)])) :
    IsCycleList (facePerm (move.cut C).map) (pullList (move.cut C).flag (L₁ ++ L₂)) := by
  let K := move.cut C
  set φ := facePerm S with hφ
  set a := S.right d with ha
  set b := S.right (φ d) with hb
  set e := φ d with he
  let q : Perm D := ((S.left * S.right) * swap a d) * swap b e
  have ret : FirstReturnOnEmbedding q (facePerm K.map) K.flag := move.cut_face_firstReturn C
  have distinct : a ≠ d ∧ b ≠ a ∧ b ≠ d ∧ e ≠ a ∧ e ≠ d ∧ b ≠ e := by
    have moved : S.left (S.right d) ≠ S.right d :=
      not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex (S.right d)
    refine ⟨C.pair_fixed_point_free d, fun h => move.1.distinct (S.right.injective h).symm, fun h => moved ?_,
      moved, move.1.distinct.symm, C.pair_fixed_point_free _⟩
    change φ d = S.right d
    have mate := congrArg S.right h
    rwa [C.pairInvolutive] at mate
  have movedφ : ∀ z : D, φ z ≠ z := not_fixed_of_colour_flip C.shore C.shore_at_next_face
  have apart : ¬ φ.SameCycle a b := move.2.2
  have bigonA : ¬ φ.SameCycle d a := C.faceDual.mate_at_differentVertex d
  have bigonB : ¬ φ.SameCycle e b := C.faceDual.mate_at_differentVertex e
  have de : φ.SameCycle d e := TwoDartCycle.sameCycle_next
  -- the shapes of the two face lists
  obtain ⟨-, nd₁, ch₁, wr₁⟩ := isCycleList_iff_isChain.mp h₁
  obtain ⟨-, nd₂, ch₂, wr₂⟩ := isCycleList_iff_isChain.mp h₂
  have ne₁ : L₁ ≠ [] := by
    rintro rfl
    exact movedφ a (wr₁ a rfl a rfl)
  have ne₂ : L₂ ≠ [] := by
    rintro rfl
    exact movedφ b (wr₂ b rfl b rfl)
  obtain ⟨chL₁, -, junction₁⟩ := List.isChain_append.mp ch₁
  obtain ⟨chL₂, -, junction₂⟩ := List.isChain_append.mp ch₂
  have aNot : a ∉ L₁ := fun h => (List.nodup_append.mp nd₁).2.2 _ h _ List.mem_cons_self rfl
  have bNot : b ∉ L₂ := fun h => (List.nodup_append.mp nd₂).2.2 _ h _ List.mem_cons_self rfl
  have head₁ : ∀ y ∈ L₁.head?, φ a = y := fun y hy => wr₁ a (by simp) y (by
    rw [Option.mem_def] at hy ⊢
    rw [List.head?_append, hy]
    rfl)
  have head₂ : ∀ y ∈ L₂.head?, φ b = y := fun y hy => wr₂ b (by simp) y (by
    rw [Option.mem_def] at hy ⊢
    rw [List.head?_append, hy]
    rfl)
  have on₁ : ∀ z ∈ L₁, φ.SameCycle z a := fun z hz =>
    h₁.sameCycle_of_mem (List.mem_append_left _ hz) (by simp)
  have on₂ : ∀ z ∈ L₂, φ.SameCycle z b := fun z hz =>
    h₂.sameCycle_of_mem (List.mem_append_left _ hz) (by simp)
  have keep₁ : ∀ z ∈ L₁, z ≠ d ∧ z ≠ e ∧ z ≠ a ∧ z ≠ b := fun z hz => by
    have h := on₁ z hz
    exact ⟨fun h' => bigonA (h' ▸ h), fun h' => bigonA (de.trans (h' ▸ h)), fun h' => aNot (h' ▸ hz),
      fun h' => apart (h' ▸ h).symm⟩
  have keep₂ : ∀ z ∈ L₂, z ≠ d ∧ z ≠ e ∧ z ≠ a ∧ z ≠ b := fun z hz => by
    have h := on₂ z hz
    exact ⟨fun h' => bigonB (de.symm.trans (h' ▸ h)), fun h' => bigonB (h' ▸ h),
      fun h' => apart (h' ▸ h), fun h' => bNot (h' ▸ hz)⟩
  have surv : ∀ z, z ≠ d ∧ z ≠ e ∧ z ≠ a ∧ z ≠ b → ∃ x, K.flag x = z := fun z h =>
    (move.cut_flag_iff C z).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have notFlag : ∀ z, (z = d ∨ z = e ∨ z = a ∨ z = b) → ∀ o, z ≠ K.flag o := by
    intro z hz o ho
    have keep := move.flag_keep C o
    rcases hz with rfl | rfl | rfl | rfl
    · exact keep.1 ho.symm
    · exact keep.2.1 ho.symm
    · exact keep.2.2.1 ho.symm
    · exact keep.2.2.2 ho.symm
  have qPlain : ∀ z, z ≠ d → z ≠ e → z ≠ a → z ≠ b → q z = φ z := fun z hd he ha hb => by
    change (S.left * S.right) (swap a d (swap b e z)) = φ z
    rw [Equiv.swap_apply_of_ne_of_ne hb he, Equiv.swap_apply_of_ne_of_ne ha hd]
  have qA : q a = e := by
    change (S.left * S.right) (swap a d (swap b e a)) = e
    rw [Equiv.swap_apply_of_ne_of_ne distinct.2.1.symm distinct.2.2.2.1.symm, Equiv.swap_apply_left]
  have qE : q e = φ b := by
    change (S.left * S.right) (swap a d (swap b e e)) = φ b
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne distinct.2.1 distinct.2.2.1]
  have qB : q b = d := by
    change (S.left * S.right) (swap a d (swap b e b)) = d
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne distinct.2.2.2.1 distinct.2.2.2.2.1]
    exact move.1.second_to_first
  have qD : q d = φ a := by
    change (S.left * S.right) (swap a d (swap b e d)) = φ a
    rw [Equiv.swap_apply_of_ne_of_ne distinct.2.2.1.symm distinct.2.2.2.2.1.symm, Equiv.swap_apply_right]
  have pow3 : ∀ z : D, (q ^ 3) z = q (q (q z)) := fun z => by
    rw [pow_succ, Perm.mul_apply, pow_succ, Perm.mul_apply, pow_one]
  have pow2 : ∀ z : D, (q ^ 2) z = q (q z) := fun z => by
    rw [pow_succ, Perm.mul_apply, pow_one]
  -- consecutive darts of one opposite face
  have plain : ∀ u v, (u ≠ d ∧ u ≠ e ∧ u ≠ a ∧ u ≠ b) → (v ≠ d ∧ v ≠ e ∧ v ≠ a ∧ v ≠ b) → φ u = v →
      Follows K.flag (facePerm K.map) u v := fun u v hu hv huv =>
    follows_of_firstReturn K.flag ret one_pos (by rw [pow_one, qPlain u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2, huv])
      (surv v hv) (fun j h₁ h₂ => absurd h₂ (by omega))
  -- from the end of one face to the start of the other
  have across : ∀ u v r t s, (u ≠ d ∧ u ≠ e ∧ u ≠ a ∧ u ≠ b) → (v ≠ d ∧ v ≠ e ∧ v ≠ a ∧ v ≠ b) →
      φ u = r → q r = t → q t = v → (r = a ∨ r = b) → (t = e ∨ t = d) → s = 3 →
      Follows K.flag (facePerm K.map) u v := by
    intro u v r t s hu hv hr ht hvv hra htd _
    refine follows_of_firstReturn K.flag ret (m := 3) (by norm_num) ?_ (surv v hv) ?_
    · rw [pow3, qPlain u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2, hr, ht, hvv]
    · intro j h₁ h₂ o
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [pow_one, qPlain u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2, hr]
        rcases hra with rfl | rfl
        · exact notFlag _ (Or.inr (Or.inr (Or.inl rfl))) o
        · exact notFlag _ (Or.inr (Or.inr (Or.inr rfl))) o
      · rw [pow2, qPlain u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2, hr, ht]
        rcases htd with rfl | rfl
        · exact notFlag _ (Or.inr (Or.inl rfl)) o
        · exact notFlag _ (Or.inl rfl) o
  apply isCycleList_pull_of_follows K.flag (by simp [ne₁])
  · refine List.nodup_append.mpr ⟨(List.nodup_append.mp nd₁).1, (List.nodup_append.mp nd₂).1,
      fun z hz w hw hzw => ?_⟩
    subst hzw
    exact apart ((on₁ z hz).symm.trans (on₂ z hw))
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact surv z (keep₁ z h)
    · exact surv z (keep₂ z h)
  · refine List.isChain_append.mpr ⟨?_, ?_, ?_⟩
    · exact chL₁.imp_of_mem_imp fun u v hu hv huv => plain u v (keep₁ u hu) (keep₁ v hv) huv
    · exact chL₂.imp_of_mem_imp fun u v hu hv huv => plain u v (keep₂ u hu) (keep₂ v hv) huv
    · intro u hu v hv
      have hu' : φ u = a := junction₁ u hu a rfl
      have hv' : φ b = v := head₂ v hv
      have uMem : u ∈ L₁ := List.mem_of_getLast? hu
      have vMem : v ∈ L₂ := List.mem_of_head? hv
      exact across u v a e 3 (keep₁ u uMem) (keep₂ v vMem) hu' qA (qE.trans hv') (Or.inl rfl) (Or.inl rfl) rfl
  · intro u hu v hv
    rw [List.getLast?_append, List.getLast?_eq_some_getLast ne₂] at hu
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hu
    rw [List.head?_append, List.head?_eq_some_head ne₁] at hv
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hv
    subst hu hv
    have hu' : φ (L₂.getLast ne₂) = b := junction₂ _ (List.getLast?_eq_some_getLast ne₂) b rfl
    have hv' : φ a = L₁.head ne₁ := head₁ _ (List.head?_eq_some_head ne₁)
    exact across _ _ b d 3 (keep₂ _ (List.getLast_mem ne₂)) (keep₁ _ (List.head_mem ne₁)) hu' qB
      (qD.trans hv') (Or.inr rfl) (Or.inr rfl) rfl

end BigonAt

end SymPlGH.Decision.Even.Open
