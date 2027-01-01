module

public import SymPlGH.Decision.Even.Open.Selector

/-!
# The map after a move of the open reduction

Section 14 and Theorem 42.1: every move of the open reduction
removes two edges, that is four darts, and leaves a plane even checkerboard map on the surviving darts, read at their
original addresses. `OpenCut` records the surviving darts with the reduced rotation, pairing and colouring. The outer
faces and the marked vertices after the move are the faces and the vertices containing an original outer or marked
dart (`OpenCut.outerOf`, `OpenCut.MarkedOf`): a move that merges faces carries the outer face onto the merged face, and
M2 marks the merged vertex when one of the two contracted vertices was marked.

`OpenCut.data_of` gives the hypotheses of the open selector after the move from five facts about the cut: original
vertices stay together, original outer darts of one new component lie on one new face, every new component reaches a
surviving outer dart, every vertex with an original mark lies on a new outer face, and the map stays plane. `connected_flag` and
`connected_of_rep` compare the components before and after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- **Two joins across a vertex.** Adding the links `S.right d ~ d` and `S.right (S.left d) ~ S.left d` to the cycles of
the rotation merges exactly the cycles of `S.right d`, of `d` and of `S.right (S.left d)` (the vertices joined by the
contraction of M2, and in the face dual the faces joined by a bigon deletion). -/
theorem eqvGen_twoJoins_iff (S : PermutationSystem D) (d u v : D) :
    Relation.EqvGen (fun u v => (S.left.SameCycle u v ∨ u = S.right d ∧ v = d) ∨
        u = S.right (S.left d) ∧ v = S.left d) u v ↔
      S.left.SameCycle u v ∨
        ((S.left.SameCycle u (S.right d) ∨ S.left.SameCycle u d ∨ S.left.SameCycle u (S.right (S.left d))) ∧
          (S.left.SameCycle v (S.right d) ∨ S.left.SameCycle v d ∨
            S.left.SameCycle v (S.right (S.left d)))) := by
  let X : D → Prop := fun u =>
    S.left.SameCycle u (S.right d) ∨ S.left.SameCycle u d ∨ S.left.SameCycle u (S.right (S.left d))
  have invariant : ∀ {u v}, S.left.SameCycle u v → (X u ↔ X v) := fun same =>
    ⟨fun h => h.imp (same.symm.trans) (Or.imp same.symm.trans same.symm.trans),
      fun h => h.imp (same.trans) (Or.imp same.trans same.trans)⟩
  change _ ↔ S.left.SameCycle u v ∨ (X u ∧ X v)
  have zd : S.left.SameCycle (S.left d) d := TwoDartCycle.sameCycle_next.symm
  constructor
  · intro link
    induction link with
    | rel u v step =>
      rcases step with (same | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact Or.inl same
      · exact Or.inr ⟨Or.inl (SameCycle.refl _ _), Or.inr (Or.inl (SameCycle.refl _ _))⟩
      · exact Or.inr ⟨Or.inr (Or.inr (SameCycle.refl _ _)), Or.inr (Or.inl zd)⟩
    | refl u => exact Or.inl (SameCycle.refl _ _)
    | symm u v _ ih => exact ih.imp SameCycle.symm And.symm
    | trans u v w _ _ first second =>
      rcases first with uv | ⟨xu, xv⟩ <;> rcases second with vw | ⟨xv', xw⟩
      · exact Or.inl (uv.trans vw)
      · exact Or.inr ⟨(invariant uv).mpr xv', xw⟩
      · exact Or.inr ⟨xu, (invariant vw).mp xv⟩
      · exact Or.inr ⟨xu, xw⟩
  · have toCentre : ∀ u, X u → Relation.EqvGen (fun u v => (S.left.SameCycle u v ∨ u = S.right d ∧ v = d) ∨
        u = S.right (S.left d) ∧ v = S.left d) u d := by
      intro u hu
      rcases hu with ua | ud | ua'
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl ua)))
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)))
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl ud))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl ua')))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
            (Relation.EqvGen.rel _ _ (Or.inl (Or.inl zd))))
    rintro (same | ⟨xu, xv⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl same))
    · exact Relation.EqvGen.trans _ _ _ (toCentre u xu) (Relation.EqvGen.symm _ _ (toCentre v xv))

/-- **The map after a move of the open reduction** (for Lemma 14.9): the surviving darts with the reduced
rotation `map.left`, pairing `map.right` and checkerboard colouring, each surviving dart read at its original address
through `flag`. A move removes four darts. -/
structure OpenCut (S : PermutationSystem D) (C : S.CheckerboardColouring) where
  /-- The surviving darts. -/
  Dart : Type
  [fintype : Fintype Dart]
  [decEq : DecidableEq Dart]
  /-- The map on the surviving darts. -/
  map : PermutationSystem Dart
  /-- Its checkerboard colouring. -/
  colouring : map.CheckerboardColouring
  /-- The original address of a surviving dart. -/
  flag : Dart ↪ D
  mate : ∀ e, flag (map.right e) = S.right (flag e)
  shore : ∀ e, colouring.shore e = C.shore (flag e)
  faceColour : ∀ e, colouring.faceColour e = C.faceColour (flag e)
  card : Fintype.card Dart + 4 = Fintype.card D

attribute [instance] OpenCut.fintype OpenCut.decEq

namespace OpenCut

variable {S : PermutationSystem D} {C : S.CheckerboardColouring} (K : OpenCut S C)

/-- The outer faces after the move: the faces containing an original outer dart. -/
def outerOf (outer : D → Prop) (e : K.Dart) : Prop :=
  ∃ f, (facePerm K.map).SameCycle e f ∧ outer (K.flag f)

/-- The marked vertices after the move: the vertices containing an original marked dart. -/
def MarkedOf (marked : D → Prop) (e : K.Dart) : Prop :=
  ∃ f, K.map.left.SameCycle e f ∧ marked (K.flag f)

omit [DecidableEq D] in
/-- A component path after the move is a component path before it, when every new rotation step stays in its
original component. -/
theorem connected_flag (step : ∀ e, S.Connected (K.flag e) (K.flag (K.map.left e))) {e f : K.Dart}
    (link : K.map.Connected e f) : S.Connected (K.flag e) (K.flag f) := by
  induction link with
  | rel x y st =>
    rcases st with st | st
    · change K.map.left x = y at st
      rw [← st]
      exact step x
    · change K.map.right x = y at st
      rw [← st, K.mate]
      exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

omit [DecidableEq D] in
/-- A component path before the move is one after it, given surviving representatives of all original darts whose
original steps are component paths after the move. -/
theorem connected_of_rep (rep : D → K.Dart) (step : ∀ x y, S.Step x y → K.map.Connected (rep x) (rep y))
    {x y : D} (link : S.Connected x y) : K.map.Connected (rep x) (rep y) := by
  induction link with
  | rel x y st => exact step x y st
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-- **The hypotheses of the open selector after a move**: original vertices stay together, the surviving outer
darts of one new component lie on one new face, every new component reaches a surviving outer dart, every vertex with
an original mark lies on a new outer face, and the map is plane. -/
theorem data_of {outer marked : D → Prop} (data : OpenSelectorData S C outer marked)
    (vertex : ∀ e f, S.left.SameCycle (K.flag e) (K.flag f) → K.map.left.SameCycle e f)
    (outerSame : ∀ e f, outer (K.flag e) → outer (K.flag f) → K.map.Connected e f →
      (facePerm K.map).SameCycle e f)
    (outerReach : ∀ e, ∃ f, K.map.Connected e f ∧ outer (K.flag f))
    (markReach : ∀ e, marked (K.flag e) → ∃ f, K.map.left.SameCycle e f ∧ K.outerOf outer f)
    (plane : K.map.planarEulerMeasure = 0) :
    OpenSelectorData K.map K.colouring (K.outerOf outer) (K.MarkedOf marked) where
  outerFace _ := exists_congr fun _ => and_congr_left' sameCycle_apply_left
  outerWhite e := by
    rintro ⟨f, same, hf⟩
    rw [← K.colouring.sameColour_of_sameFace same, K.faceColour]
    exact data.outerWhite _ hf
  outerExists e := by
    obtain ⟨f, link, hf⟩ := outerReach e
    exact ⟨f, link, f, SameCycle.refl _ _, hf⟩
  outerUnique e e' := by
    rintro ⟨f, sf, hf⟩ ⟨f', sf', hf'⟩ link
    have link' : K.map.Connected f f' :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (K.map.connected_of_mul_sameCycle sf))
        (Relation.EqvGen.trans _ _ _ link (K.map.connected_of_mul_sameCycle sf'))
    exact (sf.trans (outerSame f f' hf hf' link')).trans sf'.symm
  markedVertex _ := exists_congr fun _ => and_congr_left' sameCycle_apply_left
  markedOuter e := by
    rintro ⟨f, sf, hf⟩
    obtain ⟨g, sg, hg⟩ := markReach f hf
    exact ⟨g, sf.trans sg, hg⟩
  twoMarks a b c := by
    rintro ⟨a', sa, ha⟩ ⟨b', sb, hb⟩ ⟨c', sc, hc⟩
    rcases data.twoMarks _ _ _ ha hb hc with h | h | h
    · exact Or.inl ((sa.trans (vertex _ _ h)).trans sb.symm)
    · exact Or.inr (Or.inl ((sa.trans (vertex _ _ h)).trans sc.symm))
    · exact Or.inr (Or.inr ((sb.trans (vertex _ _ h)).trans sc.symm))
  plane := plane

/-- The surviving outer darts of one new component lie on one new face when original faces stay together. -/
theorem outerSame_of_face {outer marked : D → Prop} (data : OpenSelectorData S C outer marked)
    (step : ∀ e, S.Connected (K.flag e) (K.flag (K.map.left e)))
    (face : ∀ e f, (facePerm S).SameCycle (K.flag e) (K.flag f) → (facePerm K.map).SameCycle e f)
    (e f : K.Dart) (he : outer (K.flag e)) (hf : outer (K.flag f)) (link : K.map.Connected e f) :
    (facePerm K.map).SameCycle e f :=
  face e f (data.outerUnique _ _ he hf (K.connected_flag step link))

/-- Every new component reaches a surviving outer dart when components before the move stay together after it and
every original outer dart is joined to a surviving outer dart. -/
theorem outerReach_of_rep {outer marked : D → Prop} (data : OpenSelectorData S C outer marked)
    (rep : D → K.Dart) (self : ∀ e, rep (K.flag e) = e)
    (step : ∀ x y, S.Step x y → K.map.Connected (rep x) (rep y))
    (survive : ∀ o, outer o → ∃ f, S.Connected o (K.flag f) ∧ outer (K.flag f)) (e : K.Dart) :
    ∃ f, K.map.Connected e f ∧ outer (K.flag f) := by
  obtain ⟨o, link, ho⟩ := data.outerExists (K.flag e)
  obtain ⟨f, link', hf⟩ := survive o ho
  refine ⟨f, ?_, hf⟩
  have joined := K.connected_of_rep rep step (Relation.EqvGen.trans _ _ _ link link')
  rwa [self, self] at joined

end OpenCut

end SymPlGH.Decision.Even.Open
