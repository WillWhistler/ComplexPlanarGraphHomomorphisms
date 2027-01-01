module

public import SymPlGH.Decision.Even.Open.RecordsBigon
public import SymPlGH.Decision.Even.Open.RecordsInv

/-!
# The records after BB and WB

Theorem 42.1, Section 14, Lemma 14.9 and Theorem 14.10 (the shaded and the unshaded bigon): BB and
WB delete the two edges of a bigon `{d, facePerm S d}` whose opposite faces `O₁` (of `S.right d`) and `O₂` (of
`S.right (facePerm S d)`) are distinct. The bigon vanishes, `O₁` and `O₂` merge, and every vertex keeps its list
without the removed darts. The records after the move (`BigonAt.recInv`): the merged face is `O₁` read after
`S.right d` followed by `O₂` read after `S.right (facePerm S d)` (`BigonAt.mergedFace`); it is listed in the family of
`O₂` when `O₂` is an outer face and in that of `O₁` otherwise, so that it is outer exactly when one of the two was
(`BigonAt.facesAfter`); every other list restricts. The outer faces and the marked vertices after the move are read
off the new lists (`BigonAt.outerOf_iff`, `BigonAt.markedOf_iff`).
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
variable {verts : List (D × List D)} {blacks whites outers : List (List D)}

/-- **The merged face of BB or WB**: the face `O₁` of `S.right d` read after `S.right d`, then the face `O₂` of
`S.right (facePerm S d)` read after `S.right (facePerm S d)`, on the surviving darts. -/
def mergedFace (O₁ O₂ : List D) : List (move.cut C).Dart :=
  pullList (move.cut C).flag (cutAt (S.right d) O₁ ++ cutAt (S.right (facePerm S d)) O₂)

/-- **The face lists after BB or WB, from one old face list**: the merged face takes the place of `O₂` when
`S.right (facePerm S d)` lies on a listed outer face and of `O₁` otherwise, the other opposite face is dropped, and
every other list restricts (the bigon vanishes). -/
def facesAfter (O₁ O₂ : List D) (outers : List (List D)) (L : List D) : List (List (move.cut C).Dart) :=
  if S.right d ∈ L then
    (if S.right (facePerm S d) ∈ outers.flatten then [] else [move.mergedFace C O₁ O₂])
  else if S.right (facePerm S d) ∈ L then
    (if S.right (facePerm S d) ∈ outers.flatten then [move.mergedFace C O₁ O₂] else [])
  else nonemptyPull (move.cut C).flag L

/-- After the bigon move, the first outer face becomes the merged face unless the second dart lies
    on an outer face. -/
theorem facesAfter_first {O₁ O₂ : List D} (a₁ : S.right d ∈ O₁) :
    move.facesAfter C O₁ O₂ outers O₁ =
      if S.right (facePerm S d) ∈ outers.flatten then [] else [move.mergedFace C O₁ O₂] := by
  unfold facesAfter
  rw [ite_eq_left a₁]

/-- After the bigon move, the second outer face becomes the merged face when the second dart lies
    on an outer face, and disappears otherwise. -/
theorem facesAfter_second {O₁ O₂ : List D} (a₂ : S.right d ∉ O₂) (b₂ : S.right (facePerm S d) ∈ O₂) :
    move.facesAfter C O₁ O₂ outers O₂ =
      if S.right (facePerm S d) ∈ outers.flatten then [move.mergedFace C O₁ O₂] else [] := by
  unfold facesAfter
  rw [ite_eq_right a₂, ite_eq_left b₂]

/-- After the bigon move, every other face becomes its pullback. -/
theorem facesAfter_other {O₁ O₂ L : List D} (na : S.right d ∉ L) (nb : S.right (facePerm S d) ∉ L) :
    move.facesAfter C O₁ O₂ outers L = nonemptyPull (move.cut C).flag L := by
  unfold facesAfter
  rw [ite_eq_right na, ite_eq_right nb]

/-- **The bigon vanishes in BB and WB.** -/
theorem pullList_bigon {B : List D} (hB : IsCycleList (facePerm S) B) (hd : d ∈ B) :
    pullList (move.cut C).flag B = [] := by
  rw [pullList_eq_nil_iff]
  intro x hx o ho
  rcases move.1.sameCycle_iff.mp (hB.sameCycle_of_mem hd hx) with h | h <;> rw [h] at ho
  · exact (move.flag_keep C o).1 ho
  · exact (move.flag_keep C o).2.1 ho

omit [Fintype D] [DecidableEq D] in
include C in
/-- The two opposite faces of a bigon have one colour. -/
theorem colour_second : C.faceColour (S.right (facePerm S d)) = C.faceColour (S.right d) := by
  rw [C.colourAcrossEdge, C.colourAcrossEdge]
  exact congrArg (!·) (C.colourAtFace d)

/-- **The merged face** is a cycle of the face walk after the move. -/
theorem mergedFace_cycle {O₁ O₂ : List D} (cyc₁ : IsCycleList (facePerm S) O₁) (a₁ : S.right d ∈ O₁)
    (cyc₂ : IsCycleList (facePerm S) O₂) (b₂ : S.right (facePerm S d) ∈ O₂) :
    IsCycleList (facePerm (move.cut C).map) (move.mergedFace C O₁ O₂) :=
  move.cut_face_merged C (cyc₁.cutAt_end a₁) (cyc₂.cutAt_end b₂)

/-- Every dart of the merged face has the colour of the two opposite faces. -/
theorem mergedFace_colour {O₁ O₂ : List D} (cyc₁ : IsCycleList (facePerm S) O₁) (a₁ : S.right d ∈ O₁)
    (cyc₂ : IsCycleList (facePerm S) O₂) (b₂ : S.right (facePerm S d) ∈ O₂) :
    ∀ e ∈ move.mergedFace C O₁ O₂, C.faceColour ((move.cut C).flag e) = C.faceColour (S.right d) := by
  intro e he
  have mem := (mem_pullList _).mp he
  rcases List.mem_append.mp mem with h | h
  · exact C.sameColour_of_sameFace (cyc₁.sameCycle_of_mem a₁ (mem_of_mem_cutAt a₁ h))
  · rw [C.sameColour_of_sameFace (cyc₂.sameCycle_of_mem b₂ (mem_of_mem_cutAt b₂ h))]
    exact colour_second C

/-- **The records after BB or WB.** -/
theorem recInv (R : RecInv S C verts blacks whites outers) {O₁ O₂ : List D}
    (h₁ : O₁ ∈ blacks ++ whites ++ outers) (a₁ : S.right d ∈ O₁)
    (h₂ : O₂ ∈ blacks ++ whites ++ outers) (b₂ : S.right (facePerm S d) ∈ O₂) :
    RecInv (move.cut C).map (move.cut C).colouring
      ((move.cut C).rootVerts (restrictLists (move.cut C).flag (vertLists verts)))
      (blacks.flatMap (move.facesAfter C O₁ O₂ outers)) (whites.flatMap (move.facesAfter C O₁ O₂ outers))
      (outers.flatMap (move.facesAfter C O₁ O₂ outers)) := by
  have cyc₁ := R.face_cycle O₁ h₁
  have cyc₂ := R.face_cycle O₂ h₂
  have apart : ¬ (facePerm S).SameCycle (S.right d) (S.right (facePerm S d)) := move.2.2
  have a₂ : S.right d ∉ O₂ := fun h => apart (cyc₂.sameCycle_of_mem h b₂)
  have ne₁₂ : O₁ ≠ O₂ := fun h => a₂ (h ▸ a₁)
  have gRest : ∀ L ∈ blacks ++ whites ++ outers, L ≠ O₁ → L ≠ O₂ →
      move.facesAfter C O₁ O₂ outers L = nonemptyPull (move.cut C).flag L := fun L hL n₁ n₂ =>
    move.facesAfter_other C (fun h => n₁ (eq_of_mem_of_flatten_nodup R.faceNodup hL h₁ h a₁))
      (fun h => n₂ (eq_of_mem_of_flatten_nodup R.faceNodup hL h₂ h b₂))
  have family : ∀ (Ls : List (List D)) (c : Bool), (∀ L ∈ Ls, L ∈ blacks ++ whites ++ outers) →
      (∀ L ∈ Ls, IsCycleList (facePerm S) L ∧ ∀ x ∈ L, C.faceColour x = c) →
      ∀ L' ∈ Ls.flatMap (move.facesAfter C O₁ O₂ outers),
        IsCycleList (facePerm (move.cut C).map) L' ∧ ∀ e ∈ L', C.faceColour ((move.cut C).flag e) = c := by
    intro Ls c sub hLs L' hL'
    obtain ⟨L, hL, hL'⟩ := List.mem_flatMap.mp hL'
    have merged : L' = move.mergedFace C O₁ O₂ → (L = O₁ ∨ L = O₂) →
        IsCycleList (facePerm (move.cut C).map) L' ∧ ∀ e ∈ L', C.faceColour ((move.cut C).flag e) = c := by
      intro eq which
      rw [eq]
      refine ⟨move.mergedFace_cycle C cyc₁ a₁ cyc₂ b₂, fun e he => ?_⟩
      rw [move.mergedFace_colour C cyc₁ a₁ cyc₂ b₂ e he]
      rcases which with w | w <;> rw [w] at hL
      · exact (hLs _ hL).2 _ a₁
      · rw [← colour_second C]
        exact (hLs _ hL).2 _ b₂
    by_cases n₁ : L = O₁
    · rw [n₁, move.facesAfter_first C a₁] at hL'
      split_ifs at hL' with bo
      · simp at hL'
      · exact merged (List.mem_singleton.mp hL') (Or.inl n₁)
    by_cases n₂ : L = O₂
    · rw [n₂, move.facesAfter_second C a₂ b₂] at hL'
      split_ifs at hL' with bo
      · exact merged (List.mem_singleton.mp hL') (Or.inr n₂)
      · simp at hL'
    rw [gRest L (sub L hL) n₁ n₂] at hL'
    obtain ⟨rfl, ne⟩ := mem_nonemptyPull.mp hL'
    have cycL := (hLs L hL).1
    have gone : d ∉ L := fun h => ne (move.pullList_bigon C cycL h)
    refine ⟨move.cut_face_untouched C cycL fun y hy => ⟨fun h => gone (h ▸ hy), fun h => gone ?_,
      fun h => n₁ (eq_of_mem_of_flatten_nodup R.faceNodup (sub L hL) h₁ (h ▸ hy) a₁),
      fun h => n₂ (eq_of_mem_of_flatten_nodup R.faceNodup (sub L hL) h₂ (h ▸ hy) b₂)⟩,
      fun e he => (hLs L hL).2 _ ((mem_pullList _).mp he)⟩
    have next := cycL.apply_mem hy
    rw [h, move.1.second_to_first] at next
    exact next
  refine R.of_perm _ (restrict_vertLists R _ (move.cut_left_firstReturn C))
    (family blacks true (fun L hL => by simp [hL]) R.blackCycle)
    (family whites false (fun L hL => by simp [hL]) R.whiteCycle)
    (family outers false (fun L hL => by simp [hL]) R.outerCycle) (flatten_restrictLists _ _) ?_
  rw [flatten_flatMap_families]
  refine flatten_flatMap_perm_of_pair R.faces_nodup h₁ h₂ ne₁₂ ?_ fun L hL n₁ n₂ => ?_
  · have total : (move.facesAfter C O₁ O₂ outers O₁).flatten ++ (move.facesAfter C O₁ O₂ outers O₂).flatten =
        move.mergedFace C O₁ O₂ := by
      rw [move.facesAfter_first C a₁, move.facesAfter_second C a₂ b₂]
      split_ifs <;> simp
    rw [total, mergedFace, pullList_append]
    exact (pullList_cutAt_perm _ a₁ fun e => (move.flag_keep C e).2.2.1).append
      (pullList_cutAt_perm _ b₂ fun e => (move.flag_keep C e).2.2.2)
  · rw [gRest L hL n₁ n₂, flatten_nonemptyPull]

/-- **The outer faces after BB or WB** are the new outer lists: the merged face is outer exactly when one of the two
opposite faces was. -/
theorem outerOf_iff (R : RecInv S C verts blacks whites outers) {O₁ O₂ : List D}
    (h₁ : O₁ ∈ blacks ++ whites ++ outers) (a₁ : S.right d ∈ O₁)
    (h₂ : O₂ ∈ blacks ++ whites ++ outers) (b₂ : S.right (facePerm S d) ∈ O₂)
    (hout : ∀ x, outer x ↔ OuterListed outers x) (e : (move.cut C).Dart) :
    (move.cut C).outerOf outer e ↔ OuterListed (outers.flatMap (move.facesAfter C O₁ O₂ outers)) e := by
  have cyc₁ := R.face_cycle O₁ h₁
  have cyc₂ := R.face_cycle O₂ h₂
  have apart : ¬ (facePerm S).SameCycle (S.right d) (S.right (facePerm S d)) := move.2.2
  have a₂ : S.right d ∉ O₂ := fun h => apart (cyc₂.sameCycle_of_mem h b₂)
  have keeps := keep_next C move
  have nextFirst : S.left d ∈ O₁ := by
    have := cyc₁.apply_mem a₁
    rwa [show facePerm S (S.right d) = S.left d by
      change S.left (S.right (S.right d)) = S.left d
      rw [C.pairInvolutive]] at this
  have nextSecond : S.left (facePerm S d) ∈ O₂ := by
    have := cyc₂.apply_mem b₂
    rwa [show facePerm S (S.right (facePerm S d)) = S.left (facePerm S d) by
      change S.left (S.right (S.right (facePerm S d))) = S.left (facePerm S d)
      rw [C.pairInvolutive]] at this
  have inMerged₁ : ∀ f, (move.cut C).flag f ∈ O₁ → f ∈ move.mergedFace C O₁ O₂ := fun f hf => by
    rw [mergedFace, mem_pullList]
    exact List.mem_append_left _ (mem_cutAt hf (move.flag_keep C f).2.2.1 a₁)
  have inMerged₂ : ∀ f, (move.cut C).flag f ∈ O₂ → f ∈ move.mergedFace C O₁ O₂ := fun f hf => by
    rw [mergedFace, mem_pullList]
    exact List.mem_append_right _ (mem_cutAt hf (move.flag_keep C f).2.2.2 b₂)
  refine (move.cut C).outerOf_iff_of_lists (move.recInv C R h₁ a₁ h₂ b₂) (fun L' hL' => ?_) (fun f hf => ?_) e
  · obtain ⟨L, hL, hL'⟩ := List.mem_flatMap.mp hL'
    have hLF : L ∈ blacks ++ whites ++ outers := by simp [hL]
    by_cases n₁ : L = O₁
    · rw [n₁, move.facesAfter_first C a₁] at hL'
      split_ifs at hL' with bo
      · simp at hL'
      · rw [List.mem_singleton.mp hL']
        refine ⟨move.survivor C (S.left d) keeps.1, inMerged₁ _ ?_, ?_⟩ <;> rw [move.flag_survivor C]
        · exact nextFirst
        · exact (hout _).mpr ⟨L, hL, n₁ ▸ nextFirst⟩
    by_cases n₂ : L = O₂
    · rw [n₂, move.facesAfter_second C a₂ b₂] at hL'
      split_ifs at hL' with bo
      · rw [List.mem_singleton.mp hL']
        refine ⟨move.survivor C (S.left (facePerm S d)) keeps.2, inMerged₂ _ ?_, ?_⟩ <;>
          rw [move.flag_survivor C]
        · exact nextSecond
        · exact (hout _).mpr ⟨L, hL, n₂ ▸ nextSecond⟩
      · simp at hL'
    rw [move.facesAfter_other C (fun h => n₁ (eq_of_mem_of_flatten_nodup R.faceNodup hLF h₁ h a₁))
      (fun h => n₂ (eq_of_mem_of_flatten_nodup R.faceNodup hLF h₂ h b₂))] at hL'
    obtain ⟨rfl, ne⟩ := mem_nonemptyPull.mp hL'
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨f, hf, (hout _).mpr ⟨L, hL, (mem_pullList _).mp hf⟩⟩
  · obtain ⟨L, hL, hfL⟩ := (hout _).mp hf
    have hLF : L ∈ blacks ++ whites ++ outers := by simp [hL]
    by_cases n₁ : L = O₁
    · have fm := inMerged₁ f (n₁ ▸ hfL)
      by_cases bo : S.right (facePerm S d) ∈ outers.flatten
      · obtain ⟨L₂, hL₂, bL₂⟩ := List.mem_flatten.mp bo
        have same : L₂ = O₂ := eq_of_mem_of_flatten_nodup R.faceNodup (by simp [hL₂]) h₂ bL₂ b₂
        refine ⟨move.mergedFace C O₁ O₂, List.mem_flatMap.mpr ⟨O₂, same ▸ hL₂, ?_⟩, fm⟩
        rw [move.facesAfter_second C a₂ b₂, ite_eq_left bo]
        exact List.mem_singleton_self _
      · refine ⟨move.mergedFace C O₁ O₂, List.mem_flatMap.mpr ⟨O₁, n₁ ▸ hL, ?_⟩, fm⟩
        rw [move.facesAfter_first C a₁, ite_eq_right bo]
        exact List.mem_singleton_self _
    by_cases n₂ : L = O₂
    · have fm := inMerged₂ f (n₂ ▸ hfL)
      have bo : S.right (facePerm S d) ∈ outers.flatten := List.mem_flatten.mpr ⟨L, hL, n₂ ▸ b₂⟩
      refine ⟨move.mergedFace C O₁ O₂, List.mem_flatMap.mpr ⟨O₂, n₂ ▸ hL, ?_⟩, fm⟩
      rw [move.facesAfter_second C a₂ b₂, ite_eq_left bo]
      exact List.mem_singleton_self _
    have mem : f ∈ pullList (move.cut C).flag L := (mem_pullList _).mpr hfL
    refine ⟨pullList (move.cut C).flag L, List.mem_flatMap.mpr ⟨L, hL, ?_⟩, mem⟩
    rw [move.facesAfter_other C (fun h => n₁ (eq_of_mem_of_flatten_nodup R.faceNodup hLF h₁ h a₁))
      (fun h => n₂ (eq_of_mem_of_flatten_nodup R.faceNodup hLF h₂ h b₂))]
    exact mem_nonemptyPull.mpr ⟨rfl, List.ne_nil_of_mem mem⟩

/-- **The marked vertices after BB or WB** are those whose new list holds a dart with an original mark. -/
theorem markedOf_iff (R : RecInv S C verts blacks whites outers) {O₁ O₂ : List D}
    (h₁ : O₁ ∈ blacks ++ whites ++ outers) (a₁ : S.right d ∈ O₁)
    (h₂ : O₂ ∈ blacks ++ whites ++ outers) (b₂ : S.right (facePerm S d) ∈ O₂) (marked : D → Prop)
    (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔
      ∃ v ∈ (move.cut C).rootVerts (restrictLists (move.cut C).flag (vertLists verts)), e ∈ v.1 :: v.2 ∧
        ∃ f ∈ v.1 :: v.2, marked ((move.cut C).flag f) :=
  (move.cut C).markedOf_iff_of_recInv (move.recInv C R h₁ a₁ h₂ b₂) marked e

end BigonAt

end SymPlGH.Decision.Even.Open
