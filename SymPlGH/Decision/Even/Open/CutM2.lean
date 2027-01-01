module

public import SymPlGH.Decision.Even.Open.Cut
public import SymPlGH.Source.Checkerboard.CheckerboardMoveOrbitJoins
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoReturns

/-!
# The cut of M2

Lemma 14.8 (the contraction) and Theorem 42.1: at an unmarked vertex `z` of
degree two with distinct neighbours `x`, `x'`, the path `x - z - x'` is contracted. The darts `d`, `S.left d` of `z`
and their mates `a = S.right d` (at `x`) and `a' = S.right (S.left d)` (at `x'`) are removed, and the stars of `x` and
`x'` are spliced at the gaps of `a` and `a'`: the rotation after the move sends a dart whose old successor is `a` to
the successor of `a'`, and the other way round (`M2At.cut_left`). This is the contraction
`DegreeTwoCut.after`; faces keep their original relation (`M2At.cut_face_iff`), the two neighbours become one vertex
(`M2At.cut_vertex_iff`), the merged vertex is marked when one of the two neighbours was (`M2At.cut_markedOf_iff`),
the outer face is the old one (`M2At.cut_outerOf_iff`), and the hypotheses of the open selector hold after the move
(`M2At.cut_data`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {marked : D → Prop} {d : D}

namespace M2At

/-- The degree-two contraction at an M2 move (its protected root is the mate of `d`). -/
def degreeTwoCut (C : S.CheckerboardColouring) (move : M2At S marked d) : S.DegreeTwoCut :=
  ⟨S.right d, d, C, ⟨move.1, C.mate_at_differentVertex d, move.2.2⟩⟩

/-- **The map after M2** on the surviving darts. -/
def cut (C : S.CheckerboardColouring) (move : M2At S marked d) : OpenCut S C where
  Dart := (move.degreeTwoCut C).Survivor
  map := (move.degreeTwoCut C).after
  colouring := (move.degreeTwoCut C).afterColouring
  flag := (move.degreeTwoCut C).origin
  mate := (move.degreeTwoCut C).origin_after_right
  shore _ := rfl
  faceColour _ := rfl
  card := (move.degreeTwoCut C).card_survivor_add_four

/-- The vertices merged by M2: those of the two neighbours. -/
def Merged (S : PermutationSystem D) (d x : D) : Prop :=
  S.left.SameCycle x (S.right d) ∨ S.left.SameCycle x (S.right (S.left d))

variable (C : S.CheckerboardColouring) (move : M2At S marked d)

/-- The surviving darts are the darts other than the two darts of the vertex and their mates. -/
theorem cut_flag_iff (x : D) :
    (∃ e, (move.cut C).flag e = x) ↔
      x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d) := by
  let M := move.degreeTwoCut C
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

/-- **The rotation after M2**: the old successor, except that the gap of either removed mate is bridged to the
successor of the other. -/
theorem cut_left (e : (move.cut C).Dart) :
    (move.cut C).flag ((move.cut C).map.left e) =
      if S.left ((move.cut C).flag e) = S.right d then S.left (S.right (S.left d))
      else if S.left ((move.cut C).flag e) = S.right (S.left d) then S.left (S.right d)
      else S.left ((move.cut C).flag e) :=
  (move.degreeTwoCut C).origin_after_left e

/-- The rotation after M2 is the first return of the rotation rewired at the two contracted edges. -/
theorem cut_left_firstReturn :
    FirstReturnOnEmbedding ((S.left * swap (S.right d) d) * swap (S.right (S.left d)) (S.left d))
      (move.cut C).map.left (move.cut C).flag :=
  (move.degreeTwoCut C).left_firstReturn

/-- The faces after M2 are the old faces without the removed darts: the face permutation is the first return of
the old one. -/
theorem cut_face_firstReturn :
    FirstReturnOnEmbedding (facePerm S) (facePerm (move.cut C).map) (move.cut C).flag :=
  (move.degreeTwoCut C).face_firstReturn

/-- Faces after M2 are the old faces. -/
theorem cut_face_iff (e f : (move.cut C).Dart) :
    (facePerm (move.cut C).map).SameCycle e f ↔
      (facePerm S).SameCycle ((move.cut C).flag e) ((move.cut C).flag f) :=
  (move.degreeTwoCut C).faceSameCycle_after e f

/-- A surviving dart is not at the contracted vertex. -/
theorem flag_not_centre (e : (move.cut C).Dart) : ¬ S.left.SameCycle ((move.cut C).flag e) d := by
  intro same
  have keep := (move.cut_flag_iff C _).mp ⟨e, rfl⟩
  rcases (TwoDartCycle.sameCycle_iff move.1).mp same.symm with h | h
  · exact keep.1 h
  · exact keep.2.1 h

/-- **The vertices after M2**: two surviving darts lie at one vertex exactly when they did, or both lie at the two
merged neighbours. -/
theorem cut_vertex_iff (e f : (move.cut C).Dart) :
    (move.cut C).map.left.SameCycle e f ↔
      S.left.SameCycle ((move.cut C).flag e) ((move.cut C).flag f) ∨
        (Merged S d ((move.cut C).flag e) ∧ Merged S d ((move.cut C).flag f)) := by
  let M := move.degreeTwoCut C
  have joins := M.after_vertex_joins e f
  change (move.cut C).map.left.SameCycle e f ↔ _ at joins
  rw [joins]
  change Relation.EqvGen (fun u v => (S.left.SameCycle u v ∨ u = S.right d ∧ v = d) ∨
    u = S.right (S.left d) ∧ v = S.left d) ((move.cut C).flag e) ((move.cut C).flag f) ↔ _
  rw [eqvGen_twoJoins_iff S d]
  have strip : ∀ g : (move.cut C).Dart,
      (S.left.SameCycle ((move.cut C).flag g) (S.right d) ∨ S.left.SameCycle ((move.cut C).flag g) d ∨
        S.left.SameCycle ((move.cut C).flag g) (S.right (S.left d))) ↔ Merged S d ((move.cut C).flag g) := by
    intro g
    unfold Merged
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact absurd h (move.flag_not_centre C g)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  rw [strip e, strip f]

/-- The surviving dart at an original address that is not removed. -/
def survivor (x : D) (keep : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) :
    (move.cut C).Dart :=
  Classical.choose ((move.cut_flag_iff C x).mpr keep)

/-- A dart kept by the `M2` cut keeps its flag. -/
theorem flag_survivor (x : D) (keep : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) :
    (move.cut C).flag (move.survivor C x keep) = x :=
  Classical.choose_spec ((move.cut_flag_iff C x).mpr keep)

omit [Fintype D] [DecidableEq D] in
include C move in
/-- The successors of the two removed mates survive. -/
theorem keep_next [Finite D] :
    (S.left (S.right d) ≠ d ∧ S.left (S.right d) ≠ S.left d ∧ S.left (S.right d) ≠ S.right d ∧
      S.left (S.right d) ≠ S.right (S.left d)) ∧
    (S.left (S.right (S.left d)) ≠ d ∧ S.left (S.right (S.left d)) ≠ S.left d ∧
      S.left (S.right (S.left d)) ≠ S.right d ∧ S.left (S.right (S.left d)) ≠ S.right (S.left d)) := by
  have stepA : S.left.SameCycle (S.right d) (S.left (S.right d)) := TwoDartCycle.sameCycle_next
  have stepA' : S.left.SameCycle (S.right (S.left d)) (S.left (S.right (S.left d))) :=
    TwoDartCycle.sameCycle_next
  have zd : S.left.SameCycle d (S.left d) := TwoDartCycle.sameCycle_next
  refine ⟨⟨fun h => C.mate_at_differentVertex d (by rw [h] at stepA; exact stepA.symm), fun h => ?_,
    not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex (S.right d),
    fun h => move.2.2 (by rw [h] at stepA; exact stepA)⟩,
    ⟨fun h => C.mate_at_differentVertex (S.left d) (by rw [h] at stepA'; exact zd.symm.trans stepA'.symm),
      fun h => ?_, fun h => move.2.2 (by rw [h] at stepA'; exact stepA'.symm),
      not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex (S.right (S.left d))⟩⟩
  · exact C.pair_fixed_point_free d (S.left.injective h)
  · apply C.mate_at_differentVertex (S.left d)
    rw [S.left.injective h]
    exact zd.symm

/-- The surviving successor of the first removed mate (at the first neighbour). -/
def nextFirst : (move.cut C).Dart := move.survivor C (S.left (S.right d)) (move.keep_next C).1

/-- The surviving successor of the second removed mate (at the second neighbour). -/
def nextSecond : (move.cut C).Dart := move.survivor C (S.left (S.right (S.left d))) (move.keep_next C).2

/-- The flag of the first next dart after the M2 cut is the dart two steps round the face. -/
theorem flag_nextFirst : (move.cut C).flag (move.nextFirst C) = S.left (S.right d) :=
  move.flag_survivor C _ _

/-- The flag of the second next dart after the M2 cut is the dart three steps round the face. -/
theorem flag_nextSecond : (move.cut C).flag (move.nextSecond C) = S.left (S.right (S.left d)) :=
  move.flag_survivor C _ _

omit [Fintype D] [DecidableEq D] in
/-- The two face walks through the contracted vertex: from the first mate to the successor of the second, and from
the second mate to the successor of the first. -/
theorem face_walks (C : S.CheckerboardColouring) (move : M2At S marked d) :
    (facePerm S) (S.right d) = S.left d ∧ (facePerm S) (S.left d) = S.left (S.right (S.left d)) ∧
      (facePerm S) (S.right (S.left d)) = d ∧ (facePerm S) d = S.left (S.right d) := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · change S.left (S.right (S.right d)) = S.left d
    rw [C.pairInvolutive d]
  · change S.left (S.right (S.right (S.left d))) = d
    rw [C.pairInvolutive (S.left d), move.1.second_to_first]

omit [Fintype D] [DecidableEq D] in
/-- A merged dart is joined to the first mate. -/
theorem connected_of_merged (C : S.CheckerboardColouring) (move : M2At S marked d) [Finite D] {x : D}
    (merged : Merged S d x) : S.Connected x (S.right d) := by
  have across : S.Connected (S.right (S.left d)) (S.right d) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr (C.pairInvolutive (S.left d))))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl move.1.second_to_first))
        (Relation.EqvGen.rel _ _ (Or.inr rfl)))
  rcases merged with h | h
  · exact S.connected_of_left_sameCycle h
  · exact Relation.EqvGen.trans _ _ _ (S.connected_of_left_sameCycle h) across

/-- **The hypotheses of the open selector after M2**, with the outer face and the marked vertices transported. -/
theorem cut_data {outer : D → Prop} (data : OpenSelectorData S C outer marked) :
    OpenSelectorData (move.cut C).map (move.cut C).colouring ((move.cut C).outerOf outer)
      ((move.cut C).MarkedOf marked) := by
  let K := move.cut C
  have walks := face_walks C move
  have keepOf : ∀ e : K.Dart,
      K.flag e ≠ d ∧ K.flag e ≠ S.left d ∧ K.flag e ≠ S.right d ∧ K.flag e ≠ S.right (S.left d) :=
    fun e => (move.cut_flag_iff C _).mp ⟨e, rfl⟩
  have removed : ∀ x : D, ¬(x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) →
      x = d ∨ x = S.left d ∨ x = S.right d ∨ x = S.right (S.left d) := by
    intro x h
    by_contra none
    simp only [not_or] at none
    exact h none
  have vertex : ∀ e f, S.left.SameCycle (K.flag e) (K.flag f) → K.map.left.SameCycle e f :=
    fun e f same => (move.cut_vertex_iff C e f).mpr (Or.inl same)
  have merged : ∀ e f, Merged S d (K.flag e) → Merged S d (K.flag f) → K.map.left.SameCycle e f :=
    fun e f me mf => (move.cut_vertex_iff C e f).mpr (Or.inr ⟨me, mf⟩)
  have mergedFirst : Merged S d (K.flag (move.nextFirst C)) := by
    rw [move.flag_nextFirst C]
    exact Or.inl TwoDartCycle.sameCycle_next.symm
  have mergedSecond : Merged S d (K.flag (move.nextSecond C)) := by
    rw [move.flag_nextSecond C]
    exact Or.inr TwoDartCycle.sameCycle_next.symm
  have step : ∀ e, S.Connected (K.flag e) (K.flag (K.map.left e)) := by
    intro e
    rcases (move.cut_vertex_iff C e (K.map.left e)).mp TwoDartCycle.sameCycle_next with same | ⟨me, mf⟩
    · exact S.connected_of_left_sameCycle same
    · exact Relation.EqvGen.trans _ _ _ (connected_of_merged C move me)
        (Relation.EqvGen.symm _ _ (connected_of_merged C move mf))
  have faceStep : ∀ x, S.Connected x (facePerm S x) := fun x =>
    S.connected_of_mul_sameCycle TwoDartCycle.sameCycle_next
  -- the surviving outer darts beside the removed ones
  have along : ∀ x y, (facePerm S) x = y → S.Connected x y ∧ (outer x → outer y) := by
    rintro x y rfl
    exact ⟨faceStep x, fun h => (data.outerFace x).mpr h⟩
  have outerFirst : ∀ o, (o = d ∨ o = S.right (S.left d)) → outer o →
      S.Connected o (K.flag (move.nextFirst C)) ∧ outer (K.flag (move.nextFirst C)) := by
    have fromD := along _ _ walks.2.2.2
    have toD := along _ _ walks.2.2.1
    rw [move.flag_nextFirst C]
    rintro o (rfl | rfl) ho
    · exact ⟨fromD.1, fromD.2 ho⟩
    · exact ⟨Relation.EqvGen.trans _ _ _ toD.1 fromD.1, fromD.2 (toD.2 ho)⟩
  have outerSecond : ∀ o, (o = S.left d ∨ o = S.right d) → outer o →
      S.Connected o (K.flag (move.nextSecond C)) ∧ outer (K.flag (move.nextSecond C)) := by
    have fromZ := along _ _ walks.2.1
    have toZ := along _ _ walks.1
    rw [move.flag_nextSecond C]
    rintro o (rfl | rfl) ho
    · exact ⟨fromZ.1, fromZ.2 ho⟩
    · exact ⟨Relation.EqvGen.trans _ _ _ toZ.1 fromZ.1, fromZ.2 (toZ.2 ho)⟩
  -- representatives of the original darts
  let rep : D → K.Dart := fun x =>
    if h : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d) then move.survivor C x h
    else move.nextFirst C
  have repKeep : ∀ x (h : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)),
      K.flag (rep x) = x := fun x h => by
    simp only [rep, dite_eq_left h]
    exact move.flag_survivor C x h
  have repRemoved : ∀ x, ¬(x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) →
      rep x = move.nextFirst C := fun x h => by
    simp only [rep, dite_eq_right h]
  have self : ∀ e, rep (K.flag e) = e := fun e => K.flag.injective (repKeep _ (keepOf e))
  have mateKeep : ∀ x, (x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) →
      (S.right x ≠ d ∧ S.right x ≠ S.left d ∧ S.right x ≠ S.right d ∧ S.right x ≠ S.right (S.left d)) := by
    rintro x ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun h => h₃ ?_, fun h => h₄ ?_, fun h => h₁ ?_, fun h => h₂ ?_⟩
    · rw [← h, C.pairInvolutive]
    · rw [← h, C.pairInvolutive]
    · rw [← C.pairInvolutive x, h, C.pairInvolutive]
    · rw [← C.pairInvolutive x, h, C.pairInvolutive]
  have repStep : ∀ x y, S.Step x y → K.map.Connected (rep x) (rep y) := by
    intro x y st
    by_cases hx : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d) <;>
      by_cases hy : y ≠ d ∧ y ≠ S.left d ∧ y ≠ S.right d ∧ y ≠ S.right (S.left d)
    · rcases st with st | st
      · change S.left x = y at st
        apply K.map.connected_of_left_sameCycle
        apply vertex
        rw [repKeep x hx, repKeep y hy, ← st]
        exact TwoDartCycle.sameCycle_next
      · change S.right x = y at st
        refine Relation.EqvGen.rel _ _ (Or.inr ?_)
        change K.map.right (rep x) = rep y
        apply K.flag.injective
        rw [K.mate, repKeep x hx, repKeep y hy, st]
    · rw [repRemoved y hy]
      rcases st with st | st
      · change S.left x = y at st
        apply K.map.connected_of_left_sameCycle
        apply merged _ _ _ mergedFirst
        rw [repKeep x hx]
        have toY : S.left.SameCycle x y := st ▸ TwoDartCycle.sameCycle_next
        rcases removed y hy with rfl | rfl | rfl | rfl
        · exact absurd (S.left.injective (st.trans move.1.second_to_first.symm)) hx.2.1
        · exact absurd (S.left.injective st) hx.1
        · exact Or.inl toY
        · exact Or.inr toY
      · change S.right x = y at st
        exact absurd (st ▸ mateKeep x hx) hy
    · rw [repRemoved x hx]
      rcases st with st | st
      · change S.left x = y at st
        apply K.map.connected_of_left_sameCycle
        apply merged _ _ mergedFirst
        rw [repKeep y hy]
        have toY : S.left.SameCycle y x := (st ▸ TwoDartCycle.sameCycle_next).symm
        rcases removed x hx with rfl | rfl | rfl | rfl
        · exact absurd st.symm hy.2.1
        · exact absurd (st.symm.trans move.1.second_to_first) hy.1
        · exact Or.inl toY
        · exact Or.inr toY
      · change S.right x = y at st
        have back := mateKeep y hy
        rw [← st, C.pairInvolutive] at back
        exact absurd back hx
    · rw [repRemoved x hx, repRemoved y hy]
      exact Relation.EqvGen.refl _
  refine K.data_of data vertex (K.outerSame_of_face data step fun e f h => (move.cut_face_iff C e f).mpr h)
    (K.outerReach_of_rep data rep self repStep ?_) ?_
    ((move.degreeTwoCut C).planarEulerMeasure_after.trans data.plane)
  · intro o ho
    by_cases keep : o ≠ d ∧ o ≠ S.left d ∧ o ≠ S.right d ∧ o ≠ S.right (S.left d)
    · refine ⟨move.survivor C o keep, ?_, ?_⟩ <;> rw [move.flag_survivor C]
      · exact Relation.EqvGen.refl _
      · exact ho
    · rcases removed o keep with rfl | rfl | rfl | rfl
      · exact ⟨_, outerFirst _ (Or.inl rfl) ho⟩
      · exact ⟨_, outerSecond _ (Or.inl rfl) ho⟩
      · exact ⟨_, outerSecond _ (Or.inr rfl) ho⟩
      · exact ⟨_, outerFirst _ (Or.inr rfl) ho⟩
  · intro e hm
    obtain ⟨g, same, hg⟩ := data.markedOuter (K.flag e) hm
    by_cases keep : g ≠ d ∧ g ≠ S.left d ∧ g ≠ S.right d ∧ g ≠ S.right (S.left d)
    · refine ⟨move.survivor C g keep, vertex _ _ ?_, _, SameCycle.refl _ _, ?_⟩ <;>
        rw [move.flag_survivor C]
      · exact same
      · exact hg
    · have centre : ¬ S.left.SameCycle (K.flag e) d := move.flag_not_centre C e
      rcases removed g keep with rfl | rfl | rfl | rfl
      · exact absurd same centre
      · exact absurd (same.trans TwoDartCycle.sameCycle_next.symm) centre
      · exact ⟨_, merged _ _ (Or.inl same) mergedSecond, _, SameCycle.refl _ _,
          (outerSecond _ (Or.inr rfl) hg).2⟩
      · exact ⟨_, merged _ _ (Or.inr same) mergedFirst, _, SameCycle.refl _ _,
          (outerFirst _ (Or.inr rfl) hg).2⟩

/-- **The marks after M2**: a surviving dart is marked when it was, or when it lies at the merged vertex and one of
the two neighbours was marked. -/
theorem cut_markedOf_iff {outer : D → Prop} (data : OpenSelectorData S C outer marked) (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔
      marked ((move.cut C).flag e) ∨
        (Merged S d ((move.cut C).flag e) ∧ (marked (S.right d) ∨ marked (S.right (S.left d)))) := by
  constructor
  · rintro ⟨f, same, hf⟩
    rcases (move.cut_vertex_iff C e f).mp same with same | ⟨me, mf⟩
    · exact Or.inl ((iff_of_sameCycle_of_invariant data.markedVertex same).mp hf)
    · refine Or.inr ⟨me, mf.imp (fun h => ?_) (fun h => ?_)⟩
      · exact (iff_of_sameCycle_of_invariant data.markedVertex h).mpr hf
      · exact (iff_of_sameCycle_of_invariant data.markedVertex h).mpr hf
  · rintro (h | ⟨me, h | h⟩)
    · exact ⟨e, SameCycle.refl _ _, h⟩
    · refine ⟨move.nextFirst C, (move.cut_vertex_iff C e _).mpr (Or.inr ⟨me, ?_⟩), ?_⟩ <;>
        rw [move.flag_nextFirst C]
      · exact Or.inl TwoDartCycle.sameCycle_next.symm
      · exact (iff_of_sameCycle_of_invariant data.markedVertex TwoDartCycle.sameCycle_next).mpr h
    · refine ⟨move.nextSecond C, (move.cut_vertex_iff C e _).mpr (Or.inr ⟨me, ?_⟩), ?_⟩ <;>
        rw [move.flag_nextSecond C]
      · exact Or.inr TwoDartCycle.sameCycle_next.symm
      · exact (iff_of_sameCycle_of_invariant data.markedVertex TwoDartCycle.sameCycle_next).mpr h

end M2At

end SymPlGH.Decision.Even.Open
