module

public import SymPlGH.Decision.Even.Open.CycleReturn
public import SymPlGH.Decision.Even.Open.CutLeaf

/-!
# The record lists after LP

Lemmas 14.9 and 14.11 (the shaded leaf, the unshaded leaf with repeated host) and Section 14: at an unmarked
vertex `u = {d, S.left d}` of degree two whose two edges end at the hub and bound the face of
`d` of length two, `u` and its two edges are deleted. The rotation and the face walk after the move are the first
returns of the old ones (`LeafAt.cut_left_firstReturn_plain`, `LeafAt.cut_face_firstReturn_plain`): no two vertices
and no two faces merge, so every vertex list and every face list restricts to the surviving darts
(`LeafAt.cut_vertex_list`, `LeafAt.cut_face_list`). Listing the hub as `Lh ++ [S.right (S.left d), S.right d]` and the
face beside the petal as `Lf ++ [S.right d, S.left d]`, the new lists are `Lh` and `Lf` (`LeafAt.cut_hub_list`,
`LeafAt.cut_side_list`); the vertex `u` and the petal face vanish (`LeafAt.pullList_leaf`, `LeafAt.pullList_petal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {outer marked : D → Prop} {d : D}

namespace LeafAt

variable (C : S.CheckerboardColouring) (move : LeafAt S outer marked d)

/-- A surviving dart is none of the four removed darts. -/
theorem flag_keep (e : (move.cut C).Dart) :
    (move.cut C).flag e ≠ d ∧ (move.cut C).flag e ≠ S.left d ∧ (move.cut C).flag e ≠ S.right d ∧
      (move.cut C).flag e ≠ S.right (S.left d) :=
  (move.cut_flag_iff C _).mp ⟨e, rfl⟩

/-- A list holding a surviving dart pulls back to a nonempty list. -/
theorem pullList_ne_nil_of_keep {L : List D} {x : D} (hx : x ∈ L)
    (keep : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) :
    pullList (move.cut C).flag L ≠ [] := by
  obtain ⟨e, he⟩ := (move.cut_flag_iff C x).mpr keep
  intro h
  exact (pullList_eq_nil_iff _).mp h x hx e he

/-- **The face walk after LP**: the old one, except that the walk into the first removed mate continues after the
second removed mate. -/
theorem cut_face (e : (move.cut C).Dart) :
    (move.cut C).flag (facePerm (move.cut C).map e) =
      if facePerm S ((move.cut C).flag e) = S.right d then S.left (S.right (S.left d))
      else facePerm S ((move.cut C).flag e) :=
  (move.leafCut C).origin_after_face e

/-- **The rotation after LP is the first return of the rotation**: the hub skips the two removed mates. -/
theorem cut_left_firstReturn_plain :
    FirstReturnOnEmbedding S.left (move.cut C).map.left (move.cut C).flag := by
  intro z
  have keep := move.flag_keep C
  have pow2 : ∀ x : D, (S.left ^ 2) x = S.left (S.left x) := fun x => by rw [pow_two, Perm.mul_apply]
  have pow3 : ∀ x : D, (S.left ^ 3) x = S.left (S.left (S.left x)) := fun x => by
    rw [pow_succ, Perm.mul_apply, pow2]
  by_cases hit : S.left ((move.cut C).flag z) = S.right d
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · rw [move.cut_left C z, ite_eq_left hit, pow3, hit, move.2.2.1]
    · intro j hj hj' o
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [pow_one, hit]
        exact fun h => (keep o).2.2.1 h.symm
      · rw [pow2, hit, move.2.2.1]
        exact fun h => (keep o).2.2.2 h.symm
  · exact ⟨1, one_pos, by rw [pow_one, move.cut_left C z, ite_eq_right hit],
      fun j hj hj' => absurd hj' (by omega)⟩

/-- **The face walk after LP is the first return of the face walk**: the face beside the petal skips the first removed
mate and the second dart of `u`. -/
theorem cut_face_firstReturn_plain :
    FirstReturnOnEmbedding (facePerm S) (facePerm (move.cut C).map) (move.cut C).flag := by
  intro z
  have keep := move.flag_keep C
  obtain ⟨-, wa, wl⟩ := walks C move
  have pow2 : ∀ x : D, (facePerm S ^ 2) x = facePerm S (facePerm S x) := fun x => by rw [pow_two, Perm.mul_apply]
  have pow3 : ∀ x : D, (facePerm S ^ 3) x = facePerm S (facePerm S (facePerm S x)) := fun x => by
    rw [pow_succ, Perm.mul_apply, pow2]
  by_cases hit : facePerm S ((move.cut C).flag z) = S.right d
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · rw [move.cut_face C z, ite_eq_left hit, pow3, hit, wa, wl]
    · intro j hj hj' o
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · rw [pow_one, hit]
        exact fun h => (keep o).2.2.1 h.symm
      · rw [pow2, hit, wa]
        exact fun h => (keep o).2.1 h.symm
  · exact ⟨1, one_pos, by rw [pow_one, move.cut_face C z, ite_eq_right hit],
      fun j hj hj' => absurd hj' (by omega)⟩

/-- **Every vertex list restricts after LP**, as long as one of its darts survives. -/
theorem cut_vertex_list {V : List D} (hV : IsCycleList S.left⁻¹ V) (ne : pullList (move.cut C).flag V ≠ []) :
    IsCycleList (move.cut C).map.left⁻¹ (pullList (move.cut C).flag V) :=
  hV.pull_firstReturn (firstReturn_inv (move.cut_left_firstReturn_plain C)) ne

/-- **The vertex `u` vanishes in LP.** -/
theorem pullList_leaf {U : List D} (hU : IsCycleList S.left⁻¹ U) (hd : d ∈ U) :
    pullList (move.cut C).flag U = [] := by
  rw [pullList_eq_nil_iff]
  intro x hx e he
  have same : S.left.SameCycle d x := Perm.sameCycle_inv.mp (hU.sameCycle_of_mem hd hx)
  rcases move.1.sameCycle_iff.mp same with h | h <;> rw [h] at he
  · exact (move.flag_keep C e).1 he
  · exact (move.flag_keep C e).2.1 he

/-- **The petal face vanishes in LP.** -/
theorem pullList_petal {P : List D} (hP : IsCycleList (facePerm S) P) (hd : d ∈ P) :
    pullList (move.cut C).flag P = [] := by
  have back : facePerm S (S.right (S.left d)) = d := by
    change S.left (S.right (S.right (S.left d))) = d
    rw [C.pairInvolutive]
    exact move.1.second_to_first
  have two : TwoDartCycle (facePerm S) d :=
    ⟨(not_fixed_of_colour_flip C.shore C.shore_at_next_face d).symm, rfl, by rw [(walks C move).1, back]⟩
  rw [pullList_eq_nil_iff]
  intro x hx e he
  have same : (facePerm S).SameCycle d x := hP.sameCycle_of_mem hd hx
  rcases two.sameCycle_iff.mp same with h | h <;> rw [h] at he
  · exact (move.flag_keep C e).1 he
  · rw [(walks C move).1] at he
    exact (move.flag_keep C e).2.2.2 he

end LeafAt

end SymPlGH.Decision.Even.Open
