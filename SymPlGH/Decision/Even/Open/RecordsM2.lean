module

public import SymPlGH.Decision.Even.Open.CycleReturn
public import SymPlGH.Decision.Even.Open.CutM2

/-!
# The record lists after M2

Lemma 14.8 (the contraction) and Section 14: the open state lists every vertex by a cycle of
the inverse rotation and every face by a cycle of the face walk. At M2, with `a = S.right d` at the first neighbour
`x` and `a' = S.right (S.left d)` at the second `x'`:

* the merged vertex is listed by the list of `x` from `S.left⁻¹ a`, without its last dart `a`, followed by the list of
  `x'` after `a'` (`M2At.cut_vertex_list`);
* the two faces at the contracted vertex lose their two darts at it (`M2At.cut_face_list_first`,
  `M2At.cut_face_list_second`), and every other list restricts as it is (`M2At.cut_face_pull`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {marked : D → Prop} {d : D}

omit [Fintype D] [DecidableEq D] in
/-- The inverse rotation after a cut follows the old one at a dart whose new rotation lands where it should. -/
theorem follows_inv_of_left {E : Type} (f : E ↪ D) (r : Perm E) {u v : D} (surv : ∃ e, f e = v)
    (land : ∀ e', f e' = v → f (r e') = u) : Follows f r⁻¹ u v := by
  intro e he
  obtain ⟨e', rfl⟩ := surv
  have back : r e' = e := f.injective ((land e' rfl).trans he.symm)
  rw [← back]
  simp

namespace M2At

variable (C : S.CheckerboardColouring) (move : M2At S marked d)

/-- **The merged vertex after M2**: the list of the first neighbour from `S.left⁻¹ (S.right d)`, without its last dart
`S.right d`, followed by the list of the second neighbour after `S.right (S.left d)`. -/
theorem cut_vertex_list {dsx dsx' : List D}
    (hx : IsCycleList S.left⁻¹ (S.left⁻¹ (S.right d) :: dsx))
    (hx' : IsCycleList S.left⁻¹ (S.right (S.left d) :: dsx')) :
    IsCycleList (move.cut C).map.left⁻¹
      (pullList (move.cut C).flag (S.left⁻¹ (S.right d) :: (dsx.dropLast ++ dsx'))) := by
  let K := move.cut C
  have moved : ∀ z : D, S.left z ≠ z := not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex
  have movedInv : ∀ z : D, S.left⁻¹ z ≠ z := fun z h => by
    have back := congrArg S.left h
    simp only [Perm.coe_inv, Equiv.apply_symm_apply] at back
    exact moved z back.symm
  -- the shapes of the two vertex lists
  obtain ⟨-, ndx, chx, wrx⟩ := isCycleList_iff_isChain.mp hx
  obtain ⟨-, ndx', chx', wrx'⟩ := isCycleList_iff_isChain.mp hx'
  have dsxNe : dsx ≠ [] := by
    rintro rfl
    exact movedInv _ (wrx _ rfl _ rfl)
  have dsxNe' : dsx' ≠ [] := by
    rintro rfl
    exact movedInv _ (wrx' _ rfl _ rfl)
  have lastMem : dsx.getLast dsxNe ∈ (S.left⁻¹ (S.right d) :: dsx).getLast? := by
    rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons dsxNe]
  have lastX : dsx.getLast dsxNe = S.right d := S.left⁻¹.injective (wrx _ lastMem _ rfl)
  have lastMem' : dsx'.getLast dsxNe' ∈ (S.right (S.left d) :: dsx').getLast? := by
    rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons dsxNe']
  have last_y : dsx'.getLast dsxNe' = S.left (S.right (S.left d)) := by
    have w := wrx' _ lastMem' _ rfl
    rw [← w]
    simp
  -- the vertex list of `x` without `S.right d`
  set X := S.left⁻¹ (S.right d) :: dsx.dropLast with hX
  have split_x : S.left⁻¹ (S.right d) :: dsx = X ++ [S.right d] := by
    rw [hX, ← lastX, List.cons_append, List.dropLast_append_getLast dsxNe]
  rw [split_x] at chx ndx
  obtain ⟨chX, -, junctionX⟩ := List.isChain_append.mp chx
  have aNotX : S.right d ∉ X := by
    have := (List.nodup_append.mp ndx).2.2
    intro h
    exact this _ h _ List.mem_cons_self rfl
  have ndX : X.Nodup := (List.nodup_append.mp ndx).1
  obtain ⟨headY, chY⟩ := List.isChain_cons.mp chx'
  have ndY : dsx'.Nodup := (List.nodup_cons.mp ndx').2
  have a'NotY : S.right (S.left d) ∉ dsx' := (List.nodup_cons.mp ndx').1
  -- the vertices of the darts of both lists
  have atX : ∀ z ∈ X, S.left.SameCycle z (S.right d) := fun z hz => by
    have mem : z ∈ S.left⁻¹ (S.right d) :: dsx := by rw [split_x]; exact List.mem_append_left _ hz
    have memA : S.right d ∈ S.left⁻¹ (S.right d) :: dsx := by rw [split_x]; simp
    exact Perm.sameCycle_inv.mp (hx.sameCycle_of_mem mem memA)
  have atY : ∀ z ∈ dsx', S.left.SameCycle z (S.right (S.left d)) := fun z hz =>
    Perm.sameCycle_inv.mp (hx'.sameCycle_of_mem (List.mem_cons_of_mem _ hz) List.mem_cons_self)
  have zd : S.left.SameCycle d (S.left d) := TwoDartCycle.sameCycle_next
  have apart : ¬ S.left.SameCycle (S.right d) (S.right (S.left d)) := move.2.2
  -- every listed dart survives
  have keepX : ∀ z ∈ X, z ≠ d ∧ z ≠ S.left d ∧ z ≠ S.right d ∧ z ≠ S.right (S.left d) := fun z hz => by
    have h := atX z hz
    refine ⟨fun e => C.mate_at_differentVertex d (e ▸ h), fun e => C.mate_at_differentVertex d
      (zd.trans (e ▸ h)), fun e => aNotX (e ▸ hz), fun e => apart (e ▸ h).symm⟩
  have keepY : ∀ z ∈ dsx', z ≠ d ∧ z ≠ S.left d ∧ z ≠ S.right d ∧ z ≠ S.right (S.left d) := fun z hz => by
    have h := atY z hz
    refine ⟨fun e => C.mate_at_differentVertex (S.left d) (zd.symm.trans (e ▸ h)),
      fun e => C.mate_at_differentVertex (S.left d) (e ▸ h), fun e => apart (e ▸ h),
      fun e => a'NotY (e ▸ hz)⟩
  have surv : ∀ z, (z ≠ d ∧ z ≠ S.left d ∧ z ≠ S.right d ∧ z ≠ S.right (S.left d)) → ∃ e, K.flag e = z :=
    fun z h => (move.cut_flag_iff C z).mpr h
  -- the new rotation, read at the original addresses
  have land : ∀ (u v : D), (v ≠ d ∧ v ≠ S.left d ∧ v ≠ S.right d ∧ v ≠ S.right (S.left d)) →
      (if S.left v = S.right d then S.left (S.right (S.left d))
        else if S.left v = S.right (S.left d) then S.left (S.right d) else S.left v) = u →
      Follows K.flag K.map.left⁻¹ u v := fun u v hv hu =>
    follows_inv_of_left K.flag K.map.left (surv v hv) fun e' he' => by
      rw [move.cut_left C e', he']
      exact hu
  have plain : ∀ u, u ≠ S.right d → u ≠ S.right (S.left d) → ∀ v, S.left⁻¹ u = v →
      (v ≠ d ∧ v ≠ S.left d ∧ v ≠ S.right d ∧ v ≠ S.right (S.left d)) → Follows K.flag K.map.left⁻¹ u v := by
    intro u hua hua' v huv hv
    refine land u v hv ?_
    have back : S.left v = u := by rw [← huv]; simp
    rw [back]
    simp [hua, hua']
  have merged : S.left⁻¹ (S.right d) :: (dsx.dropLast ++ dsx') = X ++ dsx' := by rw [hX, List.cons_append]
  rw [merged]
  apply isCycleList_pull_of_follows K.flag (by simp [hX])
  · refine List.nodup_append.mpr ⟨ndX, ndY, fun z hz w hw hzw => ?_⟩
    subst hzw
    exact apart ((atX z hz).symm.trans (atY z hw))
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact surv z (keepX z h)
    · exact surv z (keepY z h)
  · refine List.isChain_append.mpr ⟨?_, ?_, ?_⟩
    · refine chX.imp_of_mem_imp fun u v hu hv huv => plain u (keepX u hu).2.2.1 (keepX u hu).2.2.2 v huv
        (keepX v hv)
    · refine chY.imp_of_mem_imp fun u v hu hv huv => plain u (keepY u hu).2.2.1 (keepY u hu).2.2.2 v huv
        (keepY v hv)
    · intro u hu v hv
      have hu' : S.left⁻¹ u = S.right d := junctionX u hu _ rfl
      have hv' : S.left⁻¹ (S.right (S.left d)) = v := headY v hv
      have vMem : v ∈ dsx' := by
        rcases dsx' with _ | ⟨w, ws⟩
        · exact absurd rfl dsxNe'
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
          rw [← hv]
          exact List.mem_cons_self
      refine land u v (keepY v vMem) ?_
      have back : S.left v = S.right (S.left d) := by rw [← hv']; simp
      have uRead : u = S.left (S.right d) := by rw [← hu']; simp
      rw [back, uRead]
      have aa' : S.right (S.left d) ≠ S.right d := fun h => apart (by rw [h])
      simp [aa']
  · intro u hu v hv
    have uLast : u = dsx'.getLast dsxNe' := by
      rw [List.getLast?_append, List.getLast?_eq_some_getLast dsxNe'] at hu
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hu
      exact hu.symm
    have vHead : v = S.left⁻¹ (S.right d) := by
      simp only [hX, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hv
      exact hv.symm
    refine land u v (keepX v (by rw [vHead, hX]; exact List.mem_cons_self)) ?_
    rw [vHead, uLast, last_y]
    simp

/-- A surviving dart is none of the four removed darts. -/
theorem flag_keep (e : (move.cut C).Dart) :
    (move.cut C).flag e ≠ d ∧ (move.cut C).flag e ≠ S.left d ∧ (move.cut C).flag e ≠ S.right d ∧
      (move.cut C).flag e ≠ S.right (S.left d) :=
  (move.cut_flag_iff C _).mp ⟨e, rfl⟩

/-- A list of darts none of which is removed pulls back to a nonempty list. -/
theorem pullList_ne_nil_of_keep {L : List D} {x : D} (hx : x ∈ L)
    (keep : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) :
    pullList (move.cut C).flag L ≠ [] := by
  obtain ⟨e, he⟩ := (move.cut_flag_iff C x).mpr keep
  intro h
  exact (pullList_eq_nil_iff _).mp h x hx e he

/-- **A vertex away from the move keeps its list after M2.** -/
theorem cut_vertex_pull {V : List D} (hV : IsCycleList S.left⁻¹ V)
    (away : ∀ y ∈ V, y ≠ d ∧ y ≠ S.left d ∧ y ≠ S.right d ∧ y ≠ S.right (S.left d)) :
    IsCycleList (move.cut C).map.left⁻¹ (pullList (move.cut C).flag V) := by
  refine hV.pull_untouched (q := ((S.left * swap (S.right d) d) * swap (S.right (S.left d)) (S.left d))⁻¹) ?_
    (firstReturn_inv (move.cut_left_firstReturn C)) ?_
  · intro y hy
    have next := away _ (hV.apply_mem hy)
    simp only [mul_inv_rev, Equiv.swap_inv, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne next.2.2.1 next.1, Equiv.swap_apply_of_ne_of_ne next.2.2.2 next.2.1]
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil V hV.ne_nil
    exact move.pullList_ne_nil_of_keep C hy (away y hy)

end M2At

end SymPlGH.Decision.Even.Open
