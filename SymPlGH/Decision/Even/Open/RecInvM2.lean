module

public import SymPlGH.Decision.Even.Open.RecordsM2
public import SymPlGH.Decision.Even.Open.RecordsInv

/-!
# The records after M2

Theorem 42.1, Section 14 and Lemma 14.8 (the contraction): M2 contracts the
vertex `z = {d, S.left d}` of degree two, so its two neighbours `x` (holding `S.right d`) and `x'` (holding
`S.right (S.left d)`) merge, `z` vanishes, and every face loses its darts at `z`. The records after the move
(`M2At.recInv`): the merged vertex is the list of `x` read after `S.right d` followed by the list of `x'` read after
`S.right (S.left d)` (`M2At.vertsAfter`), every other vertex list and every face list restricts, and every vertex
list is rooted at its first dart with a white face. The outer faces and the marked vertices after the move are read
off the new lists (`M2At.outerOf_iff`, `M2At.markedOf_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {marked : D → Prop} {d : D}

namespace M2At

variable (C : S.CheckerboardColouring) (move : M2At S marked d)
variable {verts : List (D × List D)} {blacks whites outers : List (List D)}

/-- **The vertex lists after M2, from one old vertex list**: the list of `x` gives the merged vertex, the list `X` of
`x` read after `S.right d` followed by the list `X'` of `x'` read after `S.right (S.left d)`; the list of `x'` is
dropped, its surviving darts being on the merged vertex; every other list restricts. -/
def vertsAfter (X X' V : List D) : List (List (move.cut C).Dart) :=
  if S.right d ∈ V then [pullList (move.cut C).flag (cutAt (S.right d) X ++ cutAt (S.right (S.left d)) X')]
  else if S.right (S.left d) ∈ V then []
  else nonemptyPull (move.cut C).flag V

/-- **The vertex `z` vanishes in M2.** -/
theorem pullList_vertex_z {V : List D} (hV : IsCycleList S.left⁻¹ V) (hd : d ∈ V) :
    pullList (move.cut C).flag V = [] := by
  rw [pullList_eq_nil_iff]
  intro x hx e he
  have same : S.left.SameCycle d x := Perm.sameCycle_inv.mp (hV.sameCycle_of_mem hd hx)
  rcases move.1.sameCycle_iff.mp same with h | h <;> rw [h] at he
  · exact (move.flag_keep C e).1 he
  · exact (move.flag_keep C e).2.1 he

/-- **The merged vertex of M2** is a cycle of the inverse rotation after the move. -/
theorem merged_cycle {X X' : List D} (cycX : IsCycleList S.left⁻¹ X) (aX : S.right d ∈ X)
    (cycX' : IsCycleList S.left⁻¹ X') (aX' : S.right (S.left d) ∈ X') :
    IsCycleList (move.cut C).map.left⁻¹
      (pullList (move.cut C).flag (cutAt (S.right d) X ++ cutAt (S.right (S.left d)) X')) := by
  have moved : S.left⁻¹ (S.right d) ≠ S.right d := by
    intro h
    have back : S.left (S.right d) = S.right d := by
      have := congrArg S.left h
      rw [show S.left (S.left⁻¹ (S.right d)) = S.right d by simp] at this
      exact this.symm
    exact not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex _ back
  have start := cycX.cutAt_eq_cons aX moved
  have ending := cycX.cutAt_end aX
  rw [start, List.cons_append] at ending
  have raw := move.cut_vertex_list C ending (cycX'.cutAt_start aX')
  rwa [List.dropLast_concat, ← List.cons_append, ← start] at raw

/-- **The records after M2.** -/
theorem recInv (R : RecInv S C verts blacks whites outers) {X X' : List D} (hX : X ∈ vertLists verts)
    (aX : S.right d ∈ X) (hX' : X' ∈ vertLists verts) (aX' : S.right (S.left d) ∈ X') :
    RecInv (move.cut C).map (move.cut C).colouring
      ((move.cut C).rootVerts ((vertLists verts).flatMap (move.vertsAfter C X X')))
      (restrictLists (move.cut C).flag blacks) (restrictLists (move.cut C).flag whites)
      (restrictLists (move.cut C).flag outers) := by
  have fret := move.cut_face_firstReturn C
  have cycX := R.vertList_cycle X hX
  have cycX' := R.vertList_cycle X' hX'
  have apart : ¬ S.left.SameCycle (S.right d) (S.right (S.left d)) := move.2.2
  have aX'not : S.right d ∉ X' := fun h => apart (Perm.sameCycle_inv.mp (cycX'.sameCycle_of_mem h aX'))
  have neXX : X ≠ X' := fun h => aX'not (h ▸ aX)
  have gX : move.vertsAfter C X X' X =
      [pullList (move.cut C).flag (cutAt (S.right d) X ++ cutAt (S.right (S.left d)) X')] := by
    unfold vertsAfter
    rw [ite_eq_left aX]
  have gX' : move.vertsAfter C X X' X' = [] := by
    unfold vertsAfter
    rw [ite_eq_right aX'not, ite_eq_left aX']
  have gRest : ∀ V ∈ vertLists verts, V ≠ X → V ≠ X' →
      move.vertsAfter C X X' V = nonemptyPull (move.cut C).flag V := by
    intro V hV n₁ n₂
    have na : S.right d ∉ V := fun h => n₁ (eq_of_mem_of_flatten_nodup R.vertNodup hV hX h aX)
    have na' : S.right (S.left d) ∉ V := fun h => n₂ (eq_of_mem_of_flatten_nodup R.vertNodup hV hX' h aX')
    unfold vertsAfter
    rw [ite_eq_right na, ite_eq_right na']
  have outA : ∀ e, (move.cut C).flag e ≠ S.right d := fun e => (move.flag_keep C e).2.2.1
  have outA' : ∀ e, (move.cut C).flag e ≠ S.right (S.left d) := fun e => (move.flag_keep C e).2.2.2
  refine R.of_perm _ ?_ (restrict_faceLists _ fret R.blackCycle) (restrict_faceLists _ fret R.whiteCycle)
    (restrict_faceLists _ fret R.outerCycle) ?_ ?_
  · intro l hl
    obtain ⟨V, hV, hl⟩ := List.mem_flatMap.mp hl
    by_cases n₁ : V = X
    · rw [n₁, gX, List.mem_singleton] at hl
      rw [hl]
      exact move.merged_cycle C cycX aX cycX' aX'
    by_cases n₂ : V = X'
    · rw [n₂, gX'] at hl
      simp at hl
    rw [gRest V hV n₁ n₂] at hl
    obtain ⟨rfl, ne⟩ := mem_nonemptyPull.mp hl
    have cycV := R.vertList_cycle V hV
    have gone : d ∉ V := fun h => ne (move.pullList_vertex_z C cycV h)
    refine move.cut_vertex_pull C cycV fun y hy => ⟨fun h => gone (h ▸ hy), fun h => gone ?_,
      fun h => n₁ (eq_of_mem_of_flatten_nodup R.vertNodup hV hX (h ▸ hy) aX),
      fun h => n₂ (eq_of_mem_of_flatten_nodup R.vertNodup hV hX' (h ▸ hy) aX')⟩
    have up := cycV.inv_apply_mem hy
    rw [inv_inv, h, move.1.second_to_first] at up
    exact up
  · refine flatten_flatMap_perm_of_pair R.vertLists_nodup hX hX' neXX ?_ ?_
    · rw [gX, gX']
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, pullList_append]
      exact (pullList_cutAt_perm _ aX outA).append (pullList_cutAt_perm _ aX' outA')
    · intro V hV n₁ n₂
      rw [gRest V hV n₁ n₂, flatten_nonemptyPull]
  · have := flatten_restrictLists (move.cut C).flag (blacks ++ whites ++ outers)
    simpa only [restrictLists, List.flatMap_append] using this

/-- **The outer faces after M2** are the restricted outer lists. -/
theorem outerOf_iff (R : RecInv S C verts blacks whites outers) {X X' : List D} (hX : X ∈ vertLists verts)
    (aX : S.right d ∈ X) (hX' : X' ∈ vertLists verts) (aX' : S.right (S.left d) ∈ X') {outer : D → Prop}
    (hout : ∀ x, outer x ↔ OuterListed outers x) (e : (move.cut C).Dart) :
    (move.cut C).outerOf outer e ↔ OuterListed (restrictLists (move.cut C).flag outers) e :=
  (move.cut C).outerOf_iff_restrict (move.recInv C R hX aX hX' aX') hout e

/-- **The marked vertices after M2** are those whose new list holds a dart with an original mark. -/
theorem markedOf_iff (R : RecInv S C verts blacks whites outers) {X X' : List D} (hX : X ∈ vertLists verts)
    (aX : S.right d ∈ X) (hX' : X' ∈ vertLists verts) (aX' : S.right (S.left d) ∈ X') (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔
      ∃ v ∈ (move.cut C).rootVerts ((vertLists verts).flatMap (move.vertsAfter C X X')), e ∈ v.1 :: v.2 ∧
        ∃ f ∈ v.1 :: v.2, marked ((move.cut C).flag f) :=
  (move.cut C).markedOf_iff_of_recInv (move.recInv C R hX aX hX' aX') marked e

end M2At

end SymPlGH.Decision.Even.Open
