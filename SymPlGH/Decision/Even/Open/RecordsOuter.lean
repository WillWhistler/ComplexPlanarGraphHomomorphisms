module

public import SymPlGH.Decision.Even.Open.CycleReturn
public import SymPlGH.Decision.Even.Open.CutOuter

/-!
# The record lists after BO

Lemma 14.9 (the separating bigon at the outer face) and Section 14: at a black bigon `{d, facePerm S d}` whose
two opposite faces are the outer face, the two edges of the bigon are deleted, the endpoints keep their other edges,
and the component falls into two, each with the old outer face as its outer face. Listing the outer face from the end
`S.right d` of the first edge as `S.right d :: Lα ++ S.right (facePerm S d) :: Lβ`, the outer faces of the two new
components are listed by `Lα` and by `Lβ` (`OuterBigonAt.cut_outer_first`, `OuterBigonAt.cut_outer_second`): the face
walk after the move is the first return of the split rotation, which closes `Lα` through `S.right (facePerm S d)` and
`Lβ` through `S.right d`. Every vertex list restricts (`OuterBigonAt.cut_vertex_list`), every face other than the bigon
and the outer face restricts as it is (`OuterBigonAt.cut_face_untouched`), and the bigon vanishes
(`OuterBigonAt.pullList_bigon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- **The first part of a cycle list cut at two of its darts**: in the cycle list `x :: L ++ y :: M` with `L` not
empty, `L` lists distinct darts other than `x` and `y`, consecutive along `p`, from `p x` to the dart before `y`. -/
theorem IsCycleList.first_part {p : Perm D} {x y : D} {L M : List D} (h : IsCycleList p (x :: L ++ y :: M))
    (ne : L ≠ []) :
    L.Nodup ∧ (∀ z ∈ L, z ≠ x ∧ z ≠ y) ∧ L.IsChain (fun u v => p u = v) ∧ (∀ z ∈ L.getLast?, p z = y) ∧
      (∀ z ∈ L.head?, p x = z) := by
  obtain ⟨-, nd, ch, -⟩ := isCycleList_iff_isChain.mp h
  obtain ⟨chA, -, junction⟩ := List.isChain_append.mp ch
  obtain ⟨ndA, -, apart⟩ := List.nodup_append.mp nd
  obtain ⟨xNot, ndL⟩ := List.nodup_cons.mp ndA
  obtain ⟨headL, chL⟩ := List.isChain_cons.mp chA
  refine ⟨ndL, fun z hz => ⟨fun e => xNot (e ▸ hz), apart z (List.mem_cons_of_mem _ hz) y List.mem_cons_self⟩,
    chL, fun z hz => junction z ?_ y rfl, headL⟩
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  rwa [List.getLast?_cons_cons]

omit [Fintype D] [DecidableEq D] in
/-- The second part of a cycle list cut at two of its darts is the first part of its rotation. -/
theorem IsCycleList.second_part {p : Perm D} {x y : D} {L M : List D} (h : IsCycleList p (x :: L ++ y :: M)) :
    IsCycleList p (y :: M ++ x :: L) := by
  have turned := h.rotate (x :: L).length
  rwa [List.rotate_append_length_eq] at turned

variable {S : PermutationSystem D} {outer marked : D → Prop} {d : D}

namespace OuterBigonAt

omit [DecidableEq D] in
/-- A dart on the face of the end of the first edge is not a dart of the bigon. -/
theorem not_bigon_of_outer (C : S.CheckerboardColouring) {x : D} (h : (facePerm S).SameCycle x (S.right d)) :
    x ≠ d ∧ x ≠ facePerm S d := by
  have away : ¬ (facePerm S).SameCycle d (S.right d) := C.faceDual.mate_at_differentVertex d
  refine ⟨fun e => away (e ▸ h), fun e => away ?_⟩
  rw [e] at h
  exact TwoDartCycle.sameCycle_next.trans h

variable (C : S.CheckerboardColouring) (move : OuterBigonAt S C outer marked d)

/-- A surviving dart is none of the four removed darts. -/
theorem flag_keep (e : (move.cut C).Dart) :
    (move.cut C).flag e ≠ S.right d ∧ (move.cut C).flag e ≠ d ∧ (move.cut C).flag e ≠ S.right (facePerm S d) ∧
      (move.cut C).flag e ≠ facePerm S d :=
  (move.cut_flag_iff C _).mp ⟨e, rfl⟩

/-- **A side of the outer face after BO**: a list of surviving darts, consecutive along the face walk, whose last dart
walks into a removed dart `r` that the split rotation sends to the first dart, is a face list after the move. -/
theorem side_list_of {L : List D} {r : D} (ne : L ≠ []) (nd : L.Nodup)
    (keep : ∀ x ∈ L, x ≠ S.right d ∧ x ≠ d ∧ x ≠ S.right (facePerm S d) ∧ x ≠ facePerm S d)
    (chain : L.IsChain (fun x y => facePerm S x = y)) (last : ∀ x ∈ L.getLast?, facePerm S x = r)
    (removed : ∀ o, (move.cut C).flag o ≠ r) (close : ∀ y ∈ L.head?, (S.faceDual.splitParallelPetal d).left r = y) :
    IsCycleList (facePerm (move.cut C).map) (pullList (move.cut C).flag L) := by
  have ret := move.cut_face_firstReturn C
  have plain : ∀ x ∈ L, (S.faceDual.splitParallelPetal d).left x = facePerm S x :=
    fun x hx => move.split_left_other C x (keep x hx)
  have surv : ∀ x ∈ L, ∃ e, (move.cut C).flag e = x := fun x hx => (move.cut_flag_iff C x).mpr (keep x hx)
  apply isCycleList_pull_of_follows _ ne nd surv
  · exact chain.imp_of_mem_imp fun x y hx hy hxy =>
      follows_of_firstReturn _ ret one_pos (by rw [pow_one, plain x hx, hxy]) (surv y hy)
        (fun j h₁ h₂ => absurd h₂ (by omega))
  · intro x hx y hy
    have xL : x ∈ L := List.mem_of_getLast? hx
    have yL : y ∈ L := List.mem_of_head? hy
    refine follows_of_firstReturn _ ret (m := 2) (by norm_num) ?_ (surv y yL) ?_
    · rw [pow_two, Perm.mul_apply, plain x xL, last x hx, close y hy]
    · intro j h₁ h₂ o
      have one : j = 1 := by omega
      rw [one, pow_one, plain x xL, last x hx]
      exact fun h => removed o h.symm

/-- **The first new outer face after BO**: listing the outer face as `S.right d :: Lα ++ S.right (facePerm S d) :: Lβ`,
the darts `Lα` from `S.left d` to the dart before `S.right (facePerm S d)` form a face after the move (when `Lα` is not
empty; otherwise the end of `d` had degree two and vanishes). -/
theorem cut_outer_first {Lα Lβ : List D}
    (hO : IsCycleList (facePerm S) (S.right d :: Lα ++ S.right (facePerm S d) :: Lβ)) (ne : Lα ≠ []) :
    IsCycleList (facePerm (move.cut C).map) (pullList (move.cut C).flag Lα) := by
  obtain ⟨nd, apart, chain, last, head⟩ := hO.first_part ne
  refine move.side_list_of C ne nd (fun x hx => ?_) chain last (fun o => (move.flag_keep C o).2.2.1)
    (fun y hy => ?_)
  · have onO : (facePerm S).SameCycle x (S.right d) :=
      hO.sameCycle_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx)) (by simp)
    have bigon := not_bigon_of_outer C onO
    exact ⟨(apart x hx).1, bigon.1, (apart x hx).2, bigon.2⟩
  · rw [← head y hy, (split_left_ends C).2]
    change S.left d = S.left (S.right (S.right d))
    rw [C.pairInvolutive]

/-- **The second new outer face after BO**: listing the outer face as `S.right d :: Lα ++ S.right (facePerm S d) :: Lβ`,
the darts `Lβ` from `S.left (facePerm S d)` to the dart before `S.right d` form a face after the move (when `Lβ` is not
empty; otherwise the end of `facePerm S d` had degree two and vanishes). -/
theorem cut_outer_second {Lα Lβ : List D}
    (hO : IsCycleList (facePerm S) (S.right d :: Lα ++ S.right (facePerm S d) :: Lβ)) (ne : Lβ ≠ []) :
    IsCycleList (facePerm (move.cut C).map) (pullList (move.cut C).flag Lβ) := by
  have hO' := hO.second_part
  obtain ⟨nd, apart, chain, last, head⟩ := hO'.first_part ne
  refine move.side_list_of C ne nd (fun x hx => ?_) chain last (fun o => (move.flag_keep C o).1)
    (fun y hy => ?_)
  · have onO : (facePerm S).SameCycle x (S.right d) :=
      hO'.sameCycle_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx)) (by simp)
    have bigon := not_bigon_of_outer C onO
    exact ⟨(apart x hx).2, bigon.1, (apart x hx).1, bigon.2⟩
  · rw [← head y hy, (split_left_ends C).1]
    change S.left (facePerm S d) = S.left (S.right (S.right (facePerm S d)))
    rw [C.pairInvolutive]

/-- **Every vertex list restricts after BO**, as long as one of its darts survives. -/
theorem cut_vertex_list {V : List D} (hV : IsCycleList S.left⁻¹ V) (ne : pullList (move.cut C).flag V ≠ []) :
    IsCycleList (move.cut C).map.left⁻¹ (pullList (move.cut C).flag V) :=
  hV.pull_firstReturn (firstReturn_inv (move.cut_left_firstReturn C)) ne

/-- **A face other than the bigon and the outer face keeps its list after BO.** -/
theorem cut_face_untouched {F : List D} (hF : IsCycleList (facePerm S) F)
    (away : ∀ y ∈ F, y ≠ S.right d ∧ y ≠ d ∧ y ≠ S.right (facePerm S d) ∧ y ≠ facePerm S d) :
    IsCycleList (facePerm (move.cut C).map) (pullList (move.cut C).flag F) := by
  refine hF.pull_untouched (q := (S.faceDual.splitParallelPetal d).left)
    (fun y hy => move.split_left_other C y (away y hy)) (move.cut_face_firstReturn C) ?_
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil F hF.ne_nil
  obtain ⟨e, he⟩ := (move.cut_flag_iff C y).mpr (away y hy)
  intro h
  exact (pullList_eq_nil_iff _).mp h y hy e he

/-- **The bigon vanishes in BO.** -/
theorem pullList_bigon {B : List D} (hB : IsCycleList (facePerm S) B) (hd : d ∈ B) :
    pullList (move.cut C).flag B = [] := by
  rw [pullList_eq_nil_iff]
  intro x hx o ho
  rcases move.1.sameCycle_iff.mp (hB.sameCycle_of_mem hd hx) with h | h <;> rw [h] at ho
  · exact (move.flag_keep C o).2.1 ho
  · exact (move.flag_keep C o).2.2.2 ho

end OuterBigonAt

end SymPlGH.Decision.Even.Open
