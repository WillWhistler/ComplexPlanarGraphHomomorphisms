module

public import SymPlGH.Decision.Even.Open.Cut
public import SymPlGH.Source.Checkerboard.CheckerboardMoveOrbitJoins
public import SymPlGH.Source.Checkerboard.CheckerboardBigonReturns

/-!
# The cut of BB and WB

Lemma 14.9 (the shaded bigon) and Theorem 14.10 (the unshaded bigon with distinct hosts) and Theorem 42.1: at a face `B`
of length two other than the outer face whose opposite faces `O₁` (the face of
`S.right d`) and `O₂` (the face of `S.right (facePerm S d)`) are distinct, the two edges of `B` are deleted. The four
darts `d`, `facePerm S d` and their mates are removed; the rotation after the move is the first return of the old one
(`BigonAt.cut_left_firstReturn`), vertices keep their relation (`BigonAt.cut_vertex_iff`), and `B`, `O₁`, `O₂` merge
into one face (`BigonAt.cut_face_iff`). This is the deletion `DegreeTwoCut.bigonAfter` (two degree-two
contractions in the face dual). The outer face after the move is the merged face when `O₁` or `O₂` was the outer face
(`BigonAt.cut_outerOf_iff`; never at a white bigon, `BigonAt.cut_outerOf_iff_of_white`), marks are unchanged
(`BigonAt.cut_markedOf_iff`), and the hypotheses of the open selector hold after the move (`BigonAt.cut_data`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {outer : D → Prop} {d : D}

namespace BigonAt

/-- The face-dual degree-two cut at a bigon (its protected root is the mate of `d`). -/
def dualCut (C : S.CheckerboardColouring) (move : BigonAt S outer d) : S.faceDual.DegreeTwoCut :=
  C.bigonCut (root := S.right d) (dart := d) ⟨move.1, C.faceDual.mate_at_differentVertex d, move.2.2⟩

/-- **The map after BB or WB** on the surviving darts. -/
def cut (C : S.CheckerboardColouring) (move : BigonAt S outer d) : OpenCut S C where
  Dart := (move.dualCut C).Survivor
  map := (move.dualCut C).bigonAfter
  colouring := (move.dualCut C).afterColouring.faceDual
  flag := (move.dualCut C).origin
  mate := (move.dualCut C).origin_after_right
  shore _ := rfl
  faceColour _ := rfl
  card := (move.dualCut C).card_survivor_add_four

/-- The faces merged by the deletion of the bigon: the two opposite faces. -/
def Joined (S : PermutationSystem D) (d x : D) : Prop :=
  (facePerm S).SameCycle x (S.right d) ∨ (facePerm S).SameCycle x (S.right (facePerm S d))

variable (C : S.CheckerboardColouring) (move : BigonAt S outer d)

/-- The surviving darts are the darts other than the two darts of the bigon and their mates. -/
theorem cut_flag_iff (x : D) :
    (∃ e, (move.cut C).flag e = x) ↔
      x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d) := by
  let M := move.dualCut C
  constructor
  · rintro ⟨e, rfl⟩
    have := M.origin_not_erased e
    simp only [DegreeTwoCut.erased, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have keep : x ∉ M.erased := by
      simp only [DegreeTwoCut.erased, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨M.survivorEquiv.symm ⟨x, keep⟩, M.origin_survivorEquiv_symm _⟩

/-- **The rotation after the bigon move**: the first surviving dart after the old successor. -/
theorem cut_left_firstReturn : FirstReturnOnEmbedding S.left (move.cut C).map.left (move.cut C).flag :=
  (move.dualCut C).bigon_left_firstReturn

/-- The vertices after the bigon move are the old ones. -/
theorem cut_vertex_iff (e f : (move.cut C).Dart) :
    (move.cut C).map.left.SameCycle e f ↔ S.left.SameCycle ((move.cut C).flag e) ((move.cut C).flag f) :=
  (move.dualCut C).bigonAfter_vertex_iff_old e f

/-- The face permutation after the bigon move is the first return of the old one rewired at the two removed
edges. -/
theorem cut_face_firstReturn :
    FirstReturnOnEmbedding (((S.left * S.right) * swap (S.right d) d) * swap (S.right (facePerm S d)) (facePerm S d))
      (facePerm (move.cut C).map) (move.cut C).flag :=
  (move.dualCut C).bigon_face_firstReturn

/-- A surviving dart is not on the bigon. -/
theorem flag_not_bigon (e : (move.cut C).Dart) : ¬ (facePerm S).SameCycle ((move.cut C).flag e) d := by
  intro same
  have keep := (move.cut_flag_iff C _).mp ⟨e, rfl⟩
  rcases (TwoDartCycle.sameCycle_iff move.1).mp same.symm with h | h
  · exact keep.1 h
  · exact keep.2.1 h

/-- **The faces after the bigon move**: two surviving darts lie on one face exactly when they did, or when both lie
on the two opposite faces, which merge. -/
theorem cut_face_iff (e f : (move.cut C).Dart) :
    (facePerm (move.cut C).map).SameCycle e f ↔
      (facePerm S).SameCycle ((move.cut C).flag e) ((move.cut C).flag f) ∨
        (Joined S d ((move.cut C).flag e) ∧ Joined S d ((move.cut C).flag f)) := by
  have joins := (move.dualCut C).bigonAfter_face_joins e f
  have twice := eqvGen_twoJoins_iff S.faceDual d ((move.cut C).flag e) ((move.cut C).flag f)
  have strip : ∀ g : (move.cut C).Dart,
      ((facePerm S).SameCycle ((move.cut C).flag g) (S.right d) ∨ (facePerm S).SameCycle ((move.cut C).flag g) d ∨
        (facePerm S).SameCycle ((move.cut C).flag g) (S.right (facePerm S d))) ↔
        Joined S d ((move.cut C).flag g) := by
    intro g
    unfold Joined
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact absurd h (move.flag_not_bigon C g)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  exact joins.trans (twice.trans (or_congr Iff.rfl (and_congr (strip e) (strip f))))

/-- The surviving dart at an original address that is not removed. -/
def survivor (x : D) (keep : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)) :
    (move.cut C).Dart :=
  Classical.choose ((move.cut_flag_iff C x).mpr keep)

/-- A dart kept by the bigon cut keeps its flag. -/
theorem flag_survivor (x : D) (keep : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)) :
    (move.cut C).flag (move.survivor C x keep) = x :=
  Classical.choose_spec ((move.cut_flag_iff C x).mpr keep)

omit [Fintype D] [DecidableEq D] in
include C move in
/-- The successors of the two darts of the bigon at their vertices survive; they lie on the two opposite faces. -/
theorem keep_next [Finite D] :
    (S.left d ≠ d ∧ S.left d ≠ facePerm S d ∧ S.left d ≠ S.right d ∧ S.left d ≠ S.right (facePerm S d)) ∧
    (S.left (facePerm S d) ≠ d ∧ S.left (facePerm S d) ≠ facePerm S d ∧ S.left (facePerm S d) ≠ S.right d ∧
      S.left (facePerm S d) ≠ S.right (facePerm S d)) := by
  have onFirst : (facePerm S) (S.right d) = S.left d := by
    change S.left (S.right (S.right d)) = S.left d
    rw [C.pairInvolutive d]
  have onSecond : (facePerm S) (S.right (facePerm S d)) = S.left (facePerm S d) := by
    change S.left (S.right (S.right (facePerm S d))) = S.left (facePerm S d)
    rw [C.pairInvolutive]
  have atEnd : S.left.SameCycle (S.right d) (facePerm S d) := TwoDartCycle.sameCycle_next
  have stepD : S.left.SameCycle d (S.left d) := TwoDartCycle.sameCycle_next
  have stepE : S.left.SameCycle (facePerm S d) (S.left (facePerm S d)) := TwoDartCycle.sameCycle_next
  have apart : ¬ (facePerm S).SameCycle (S.right d) (S.right (facePerm S d)) := move.2.2
  refine ⟨⟨not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex d, fun h => ?_, fun h => ?_,
    fun h => ?_⟩, ⟨fun h => ?_, not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex (facePerm S d),
    fun h => ?_, fun h => ?_⟩⟩
  · exact C.pair_fixed_point_free d (S.left.injective h).symm
  · exact C.mate_at_differentVertex d (h ▸ stepD)
  · apply apart
    rw [← h, ← onFirst]
    exact TwoDartCycle.sameCycle_next
  · have reach := atEnd.trans stepE
    rw [h] at reach
    exact C.mate_at_differentVertex d reach.symm
  · apply apart
    have toFirst : (facePerm S).SameCycle (S.right (facePerm S d)) (S.right d) := by
      rw [← h, ← onSecond]
      exact TwoDartCycle.sameCycle_next
    exact toFirst.symm
  · exact C.mate_at_differentVertex (facePerm S d) (h ▸ stepE)

/-- **The hypotheses of the open selector after BB or WB**, with the outer face and the marks transported. -/
theorem cut_data {marked : D → Prop} (data : OpenSelectorData S C outer marked) :
    OpenSelectorData (move.cut C).map (move.cut C).colouring ((move.cut C).outerOf outer)
      ((move.cut C).MarkedOf marked) := by
  let K := move.cut C
  have keepOf : ∀ e : K.Dart,
      K.flag e ≠ d ∧ K.flag e ≠ facePerm S d ∧ K.flag e ≠ S.right d ∧ K.flag e ≠ S.right (facePerm S d) :=
    fun e => (move.cut_flag_iff C _).mp ⟨e, rfl⟩
  have removed : ∀ x : D, ¬(x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)) →
      x = d ∨ x = facePerm S d ∨ x = S.right d ∨ x = S.right (facePerm S d) := by
    intro x h
    by_contra none
    simp only [not_or] at none
    exact h none
  have vertex : ∀ e f, S.left.SameCycle (K.flag e) (K.flag f) → K.map.left.SameCycle e f :=
    fun e f h => (move.cut_vertex_iff C e f).mpr h
  have step : ∀ e, S.Connected (K.flag e) (K.flag (K.map.left e)) := fun e =>
    S.connected_of_left_sameCycle ((move.cut_vertex_iff C e (K.map.left e)).mp TwoDartCycle.sameCycle_next)
  have onFirst : (facePerm S) (S.right d) = S.left d := by
    change S.left (S.right (S.right d)) = S.left d
    rw [C.pairInvolutive d]
  have onSecond : (facePerm S) (S.right (facePerm S d)) = S.left (facePerm S d) := by
    change S.left (S.right (S.right (facePerm S d))) = S.left (facePerm S d)
    rw [C.pairInvolutive]
  have keeps := keep_next C move
  let first := move.survivor C (S.left d) keeps.1
  let second := move.survivor C (S.left (facePerm S d)) keeps.2
  have flagFirst : K.flag first = S.left d := move.flag_survivor C _ _
  have flagSecond : K.flag second = S.left (facePerm S d) := move.flag_survivor C _ _
  have joinedFirst : Joined S d (K.flag first) := by
    rw [flagFirst, ← onFirst]
    exact Or.inl TwoDartCycle.sameCycle_next.symm
  have joinedSecond : Joined S d (K.flag second) := by
    rw [flagSecond, ← onSecond]
    exact Or.inr TwoDartCycle.sameCycle_next.symm
  have anchorsFace : (facePerm K.map).SameCycle first second :=
    (move.cut_face_iff C first second).mpr (Or.inr ⟨joinedFirst, joinedSecond⟩)
  have anchors : K.map.Connected first second := K.map.connected_of_mul_sameCycle anchorsFace
  have notOuterNext : ¬ outer (facePerm S d) := fun h => move.2.1 ((data.outerFace d).mp h)
  have outerFirst : outer (S.right d) → outer (K.flag first) := fun h => by
    rw [flagFirst, ← onFirst]
    exact (data.outerFace _).mpr h
  have outerSecond : outer (S.right (facePerm S d)) → outer (K.flag second) := fun h => by
    rw [flagSecond, ← onSecond]
    exact (data.outerFace _).mpr h
  -- representatives: removed darts at the vertex of `d` go to `first`, the others to `second`
  let rep : D → K.Dart := fun x =>
    if h : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d) then move.survivor C x h
    else if S.left.SameCycle x d then first else second
  have repKeep : ∀ x (h : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)),
      K.flag (rep x) = x := fun x h => by
    simp only [rep, dite_eq_left h]
    exact move.flag_survivor C x h
  have self : ∀ e, rep (K.flag e) = e := fun e => K.flag.injective (repKeep _ (keepOf e))
  have atD : S.left.SameCycle (S.right (facePerm S d)) d := by
    have back : S.left (S.right (facePerm S d)) = d := move.1.second_to_first
    have reach : S.left.SameCycle (S.right (facePerm S d)) (S.left (S.right (facePerm S d))) :=
      TwoDartCycle.sameCycle_next
    rwa [back] at reach
  have atE : S.left.SameCycle (S.right d) (facePerm S d) := TwoDartCycle.sameCycle_next
  have repVertex : ∀ x, S.left.SameCycle (K.flag (rep x)) x := by
    intro x
    by_cases h : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)
    · rw [repKeep x h]
    · by_cases near : S.left.SameCycle x d
      · simp only [rep, dite_eq_right h, ite_eq_left near]
        rw [flagFirst]
        exact (TwoDartCycle.sameCycle_next.symm.trans near.symm)
      · simp only [rep, dite_eq_right h, ite_eq_right near]
        rw [flagSecond]
        rcases removed x h with rfl | rfl | rfl | rfl
        · exact absurd (SameCycle.refl _ _) near
        · exact TwoDartCycle.sameCycle_next.symm
        · exact TwoDartCycle.sameCycle_next.symm.trans atE.symm
        · exact absurd atD near
  have repAnchor : ∀ x, ¬(x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)) →
      K.map.Connected (rep x) first := by
    intro x h
    by_cases near : S.left.SameCycle x d
    · simp only [rep, dite_eq_right h, ite_eq_left near]
      exact Relation.EqvGen.refl _
    · simp only [rep, dite_eq_right h, ite_eq_right near]
      exact Relation.EqvGen.symm _ _ anchors
  have mateKeep : ∀ x, (x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)) →
      (S.right x ≠ d ∧ S.right x ≠ facePerm S d ∧ S.right x ≠ S.right d ∧
        S.right x ≠ S.right (facePerm S d)) := by
    rintro x ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun h => h₃ ?_, fun h => h₄ ?_, fun h => h₁ ?_, fun h => h₂ ?_⟩
    · rw [← h, C.pairInvolutive]
    · rw [← h, C.pairInvolutive]
    · rw [← C.pairInvolutive x, h, C.pairInvolutive]
    · rw [← C.pairInvolutive x, h, C.pairInvolutive]
  have repStep : ∀ x y, S.Step x y → K.map.Connected (rep x) (rep y) := by
    intro x y st
    rcases st with st | st
    · change S.left x = y at st
      apply K.map.connected_of_left_sameCycle
      apply vertex
      refine (repVertex x).trans (SameCycle.trans ?_ (repVertex y).symm)
      rw [← st]
      exact TwoDartCycle.sameCycle_next
    · change S.right x = y at st
      by_cases hx : x ≠ d ∧ x ≠ facePerm S d ∧ x ≠ S.right d ∧ x ≠ S.right (facePerm S d)
      · have hy := mateKeep x hx
        rw [st] at hy
        refine Relation.EqvGen.rel _ _ (Or.inr ?_)
        change K.map.right (rep x) = rep y
        apply K.flag.injective
        rw [K.mate, repKeep x hx, repKeep y hy, st]
      · have hy : ¬(y ≠ d ∧ y ≠ facePerm S d ∧ y ≠ S.right d ∧ y ≠ S.right (facePerm S d)) := by
          intro hy
          have back := mateKeep y hy
          rw [← st, C.pairInvolutive] at back
          exact hx back
        exact Relation.EqvGen.trans _ _ _ (repAnchor x hx) (Relation.EqvGen.symm _ _ (repAnchor y hy))
  refine K.data_of data vertex
    (K.outerSame_of_face data step fun e f h => (move.cut_face_iff C e f).mpr (Or.inl h))
    (K.outerReach_of_rep data rep self repStep ?_) ?_
    ((move.dualCut C).bigonAfter_planarEulerMeasure.trans data.plane)
  · intro o ho
    by_cases keep : o ≠ d ∧ o ≠ facePerm S d ∧ o ≠ S.right d ∧ o ≠ S.right (facePerm S d)
    · refine ⟨move.survivor C o keep, ?_, ?_⟩ <;> rw [move.flag_survivor C]
      · exact Relation.EqvGen.refl _
      · exact ho
    · rcases removed o keep with rfl | rfl | rfl | rfl
      · exact absurd ho move.2.1
      · exact absurd ho notOuterNext
      · refine ⟨first, ?_, outerFirst ho⟩
        rw [flagFirst, ← onFirst]
        exact S.connected_of_mul_sameCycle TwoDartCycle.sameCycle_next
      · refine ⟨second, ?_, outerSecond ho⟩
        rw [flagSecond, ← onSecond]
        exact S.connected_of_mul_sameCycle TwoDartCycle.sameCycle_next
  · intro e hm
    obtain ⟨g, same, hg⟩ := data.markedOuter (K.flag e) hm
    by_cases keep : g ≠ d ∧ g ≠ facePerm S d ∧ g ≠ S.right d ∧ g ≠ S.right (facePerm S d)
    · refine ⟨move.survivor C g keep, vertex _ _ ?_, _, SameCycle.refl _ _, ?_⟩ <;>
        rw [move.flag_survivor C]
      · exact same
      · exact hg
    · rcases removed g keep with rfl | rfl | rfl | rfl
      · exact absurd hg move.2.1
      · exact absurd hg notOuterNext
      · refine ⟨second, vertex _ _ ?_, first, anchorsFace.symm, outerFirst hg⟩
        rw [flagSecond]
        exact same.trans (atE.trans TwoDartCycle.sameCycle_next)
      · refine ⟨first, vertex _ _ ?_, second, anchorsFace, outerSecond hg⟩
        rw [flagFirst]
        exact same.trans (atD.trans TwoDartCycle.sameCycle_next)

/-- The marks after BB or WB are the old ones. -/
theorem cut_markedOf_iff {marked : D → Prop} (data : OpenSelectorData S C outer marked)
    (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔ marked ((move.cut C).flag e) := by
  constructor
  · rintro ⟨f, same, hf⟩
    exact (iff_of_sameCycle_of_invariant data.markedVertex ((move.cut_vertex_iff C e f).mp same)).mp hf
  · exact fun h => ⟨e, SameCycle.refl _ _, h⟩

end BigonAt

end SymPlGH.Decision.Even.Open
