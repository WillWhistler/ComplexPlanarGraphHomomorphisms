module

public import SymPlGH.Decision.Even.Open.RecordsOuter
public import SymPlGH.Decision.Even.Open.RecordsInv

/-!
# The records after BO

Theorem 42.1, Section 14 and Lemma 14.9 (the separating bigon at the outer face): BO deletes the two edges of a black
bigon `{d, facePerm S d}` whose two opposite faces are the outer face `O`; the bigon vanishes, every vertex keeps its
list without the removed darts, and `O` falls into its two sides. The records after the move (`OuterBigonAt.recInv`):
the outer list holding `S.right d`, read after `S.right d`, is cut at `S.right (facePerm S d)` into its two sides
(`OuterBigonAt.sideFirst`, `OuterBigonAt.sideSecond`), each an outer face after the move; every other list restricts
(`OuterBigonAt.facesAfter`). The outer faces and the marked vertices after the move are read off the new lists
(`OuterBigonAt.outerOf_iff`, `OuterBigonAt.markedOf_iff`). The two ends of the bigon lie on one face by the selector
data (`OuterBigonAt.parallel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OuterBigonAt

/-- **The first side of the outer face after BO**: the darts of `O` after `S.right d` up to the dart before
`S.right (facePerm S d)`. -/
def sideFirst (S : PermutationSystem D) (d : D) (O : List D) : List D :=
  (cutAt (S.right d) O).take ((cutAt (S.right d) O).idxOf (S.right (facePerm S d)))

/-- **The second side of the outer face after BO**: the darts of `O` after `S.right (facePerm S d)` up to the dart
before `S.right d`. -/
def sideSecond (S : PermutationSystem D) (d : D) (O : List D) : List D :=
  (cutAt (S.right d) O).drop ((cutAt (S.right d) O).idxOf (S.right (facePerm S d)) + 1)

variable {S : PermutationSystem D} {outer marked : D → Prop} {d : D}

omit [Fintype D] in
/-- When the second dart lies in the cut face, the cut face splits into the first side, that dart
    and the second side. -/
theorem cutAt_eq_sides {O : List D} (hb : S.right (facePerm S d) ∈ cutAt (S.right d) O) :
    cutAt (S.right d) O = sideFirst S d O ++ S.right (facePerm S d) :: sideSecond S d O :=
  eq_take_idxOf_append hb

variable (C : S.CheckerboardColouring) (move : OuterBigonAt S C outer marked d)
variable {verts : List (D × List D)} {blacks whites outers : List (List D)}

/-- **The face lists after BO, from one old face list**: the face holding `S.right d` falls into its two sides, and
every other list restricts (the bigon vanishes). -/
def facesAfter (L : List D) : List (List (move.cut C).Dart) :=
  if S.right d ∈ L then
    nonemptyPull (move.cut C).flag (sideFirst S d L) ++ nonemptyPull (move.cut C).flag (sideSecond S d L)
  else nonemptyPull (move.cut C).flag L

omit [Fintype D] in
include C move in
/-- On the face of `S.right d`, the end of the second edge of the bigon comes after `S.right d`. -/
theorem second_mem_cutAt {L : List D} (cycL : IsCycleList (facePerm S) L) (aL : S.right d ∈ L)
    (same : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d))) :
    S.right (facePerm S d) ∈ cutAt (S.right d) L :=
  mem_cutAt (cycL.mem_of_sameCycle aL same) (fun h => move.1.distinct (S.right.injective h).symm) aL

/-- Every new face list from an old list restricts a part of it. -/
theorem facesAfter_sub {L : List D} {L' : List (move.cut C).Dart} (h : L' ∈ move.facesAfter C L) :
    ∃ M : List D, (∀ x ∈ M, x ∈ L) ∧ L' = pullList (move.cut C).flag M ∧ pullList (move.cut C).flag M ≠ [] := by
  unfold facesAfter at h
  split_ifs at h with aL
  · rcases List.mem_append.mp h with h | h <;> obtain ⟨rfl, ne⟩ := mem_nonemptyPull.mp h
    · exact ⟨_, fun x hx => mem_of_mem_cutAt aL (List.mem_of_mem_take hx), rfl, ne⟩
    · exact ⟨_, fun x hx => mem_of_mem_cutAt aL (List.mem_of_mem_drop hx), rfl, ne⟩
  · obtain ⟨rfl, ne⟩ := mem_nonemptyPull.mp h
    exact ⟨L, fun x hx => hx, rfl, ne⟩

/-- **The records after BO**, given that the two ends of the bigon lie on one face (`OuterBigonAt.parallel`). -/
theorem recInv (R : RecInv S C verts blacks whites outers)
    (same : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d))) :
    RecInv (move.cut C).map (move.cut C).colouring
      ((move.cut C).rootVerts (restrictLists (move.cut C).flag (vertLists verts)))
      (blacks.flatMap (move.facesAfter C)) (whites.flatMap (move.facesAfter C))
      (outers.flatMap (move.facesAfter C)) := by
  have family : ∀ (Ls : List (List D)) (c : Bool),
      (∀ L ∈ Ls, IsCycleList (facePerm S) L ∧ ∀ x ∈ L, C.faceColour x = c) →
      ∀ L' ∈ Ls.flatMap (move.facesAfter C),
        IsCycleList (facePerm (move.cut C).map) L' ∧ ∀ e ∈ L', C.faceColour ((move.cut C).flag e) = c := by
    intro Ls c hLs L' hL'
    obtain ⟨L, hL, hL'⟩ := List.mem_flatMap.mp hL'
    have cycL := (hLs L hL).1
    obtain ⟨M, sub, eq, ne⟩ := move.facesAfter_sub C hL'
    refine ⟨?_, fun e he => (hLs L hL).2 _ (sub _ ((mem_pullList _).mp (eq ▸ he)))⟩
    unfold facesAfter at hL'
    split_ifs at hL' with aL
    · have split := cutAt_eq_sides (move.second_mem_cutAt C cycL aL same)
      have hO : IsCycleList (facePerm S)
          (S.right d :: sideFirst S d L ++ S.right (facePerm S d) :: sideSecond S d L) := by
        have start := cycL.cutAt_start aL
        rw [split] at start
        exact start
      rcases List.mem_append.mp hL' with h | h <;> obtain ⟨rfl, ne'⟩ := mem_nonemptyPull.mp h
      · exact move.cut_outer_first C hO fun h' => ne' (by rw [h']; rfl)
      · exact move.cut_outer_second C hO fun h' => ne' (by rw [h']; rfl)
    · obtain ⟨rfl, ne'⟩ := mem_nonemptyPull.mp hL'
      have gone : d ∉ L := fun h => ne' (move.pullList_bigon C cycL h)
      refine move.cut_face_untouched C cycL fun y hy => ⟨fun h => aL (h ▸ hy), fun h => gone (h ▸ hy),
        fun h => aL (cycL.mem_of_sameCycle (h ▸ hy) same.symm), fun h => gone ?_⟩
      have next := cycL.apply_mem hy
      rw [h, move.1.second_to_first] at next
      exact next
  have each : ∀ L ∈ blacks ++ whites ++ outers,
      (move.facesAfter C L).flatten.Perm (pullList (move.cut C).flag L) := by
    intro L hL
    have cycL := R.face_cycle L hL
    unfold facesAfter
    split_ifs with aL
    · have split := cutAt_eq_sides (move.second_mem_cutAt C cycL aL same)
      rw [List.flatten_append, flatten_nonemptyPull, flatten_nonemptyPull]
      refine List.Perm.trans ?_ (pullList_cutAt_perm _ aL fun e => (move.flag_keep C e).1)
      refine List.Perm.of_eq ?_
      rw [split, pullList_append, pullList_cons_out _ (fun e => (move.flag_keep C e).2.2.1)]
    · rw [flatten_nonemptyPull]
  refine R.of_perm _ (restrict_vertLists R _ (move.cut_left_firstReturn C)) (family blacks true R.blackCycle)
    (family whites false R.whiteCycle) (family outers false R.outerCycle) (flatten_restrictLists _ _) ?_
  rw [flatten_flatMap_families]
  exact flatten_flatMap_perm_of_each each

/-- **The outer faces after BO** are the new outer lists: the two sides of the old outer face and the other outer
lists restricted. -/
theorem outerOf_iff (R : RecInv S C verts blacks whites outers)
    (same : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d)))
    (hout : ∀ x, outer x ↔ OuterListed outers x) (e : (move.cut C).Dart) :
    (move.cut C).outerOf outer e ↔ OuterListed (outers.flatMap (move.facesAfter C)) e := by
  refine (move.cut C).outerOf_iff_of_lists (move.recInv C R same) (fun L' hL' => ?_) (fun f hf => ?_) e
  · obtain ⟨L, hL, hL'⟩ := List.mem_flatMap.mp hL'
    obtain ⟨M, sub, rfl, ne⟩ := move.facesAfter_sub C hL'
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨f, hf, (hout _).mpr ⟨L, hL, sub _ ((mem_pullList _).mp hf)⟩⟩
  · obtain ⟨L, hL, hfL⟩ := (hout _).mp hf
    have cycL := (R.outerCycle L hL).1
    have keep := move.flag_keep C f
    by_cases aL : S.right d ∈ L
    · have split := cutAt_eq_sides (move.second_mem_cutAt C cycL aL same)
      have inCut := mem_cutAt hfL keep.1 aL
      rw [split] at inCut
      rcases List.mem_append.mp inCut with h | h
      · have mem : f ∈ pullList (move.cut C).flag (sideFirst S d L) := (mem_pullList _).mpr h
        refine ⟨_, List.mem_flatMap.mpr ⟨L, hL, ?_⟩, mem⟩
        unfold facesAfter
        rw [ite_eq_left aL]
        exact List.mem_append_left _ (mem_nonemptyPull.mpr ⟨rfl, List.ne_nil_of_mem mem⟩)
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h keep.2.2.1
        · have mem : f ∈ pullList (move.cut C).flag (sideSecond S d L) := (mem_pullList _).mpr h
          refine ⟨_, List.mem_flatMap.mpr ⟨L, hL, ?_⟩, mem⟩
          unfold facesAfter
          rw [ite_eq_left aL]
          exact List.mem_append_right _ (mem_nonemptyPull.mpr ⟨rfl, List.ne_nil_of_mem mem⟩)
    · have mem : f ∈ pullList (move.cut C).flag L := (mem_pullList _).mpr hfL
      refine ⟨_, List.mem_flatMap.mpr ⟨L, hL, ?_⟩, mem⟩
      unfold facesAfter
      rw [ite_eq_right aL]
      exact mem_nonemptyPull.mpr ⟨rfl, List.ne_nil_of_mem mem⟩

/-- **The marked vertices after BO** are those whose new list holds a dart with an original mark. -/
theorem markedOf_iff (R : RecInv S C verts blacks whites outers)
    (same : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d))) (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔
      ∃ v ∈ (move.cut C).rootVerts (restrictLists (move.cut C).flag (vertLists verts)), e ∈ v.1 :: v.2 ∧
        ∃ f ∈ v.1 :: v.2, marked ((move.cut C).flag f) :=
  (move.cut C).markedOf_iff_of_recInv (move.recInv C R same) marked e

end OuterBigonAt

end SymPlGH.Decision.Even.Open
