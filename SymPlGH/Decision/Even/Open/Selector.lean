module

public import SymPlGH.Source.Permutation.PermutationCheckerboardMoveExists
public import SymPlGH.Decision.Even.Open.SelectorCount

/-!
# The open selector of the even decision procedure

Lemma 14.5 (the selector) and Section 14. The live core is a plane bipartite map with even degrees:
`left` is the rotation at the
vertices, `right` the pairing of the two darts of an edge, `facePerm = left * right` the face permutation, and black
is `faceColour = true`. Every component has one outer face, which is white; at most two vertices are marked, and they
lie on the outer face. A move of the open reduction at a dart is

* **M2** (`M2At`): an unmarked vertex of degree two with distinct neighbours;
* **BB / WB** (`BigonAt`): a face of length two other than the outer face with distinct opposite faces;
* **LP** (`LeafAt`): an unmarked vertex of degree two whose two edges end at one vertex and bound a face of length two
  other than the outer face;
* **BO** (`OuterBigonAt`): a black face of length two whose two opposite faces are the outer face.

`openSelector`: the component of every dart has a move. The proof is the Euler count of Lemma 14.5 with two marks
(`exists_twoDartCycle_off`), then the case analysis of the text. A vertex of degree two whose neighbours coincide, or a
face of length two whose opposite faces coincide and are not the outer face, cuts off a disk containing no mark and not
the outer face, in which the closed selector of Theorem 42.1 (`exists_checkerboardMove`) finds a configuration
(`splitParallelPetal_leaf_or_smaller_inside`, in the map or in its face dual). Every flag of the cut-off side lies off
the outer face, so the configuration is a move of the open reduction.

`LeafAt.hub_moved_of_white`: in a component with a white outer face, the hub of a white leaf petal has a third dart, so
no white petal is terminal (the case Lemma 14.11 does not occur) and no detached tree carries a host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

/-! ## (a) The open selector -/

section Selector

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The face permutation of a map: `φ = left * right` (`left` the rotation at the vertices, `right` the pairing of
the darts of an edge). -/
abbrev facePerm (S : PermutationSystem D) : Perm D := S.left * S.right

/-- **M2**: an unmarked vertex of degree two with distinct neighbours. -/
def M2At (S : PermutationSystem D) (marked : D → Prop) (d : D) : Prop :=
  TwoDartCycle S.left d ∧ ¬ marked d ∧ ¬ S.left.SameCycle (S.right d) (S.right (S.left d))

/-- **BB / WB**: a face of length two other than the outer face whose two opposite faces are distinct (BB when
its colour is black, WB when white). -/
def BigonAt (S : PermutationSystem D) (outer : D → Prop) (d : D) : Prop :=
  TwoDartCycle (facePerm S) d ∧ ¬ outer d ∧
    ¬ (facePerm S).SameCycle (S.right d) (S.right (facePerm S d))

/-- **LP**: an unmarked vertex of degree two whose two edges are consecutive at one vertex and bound a face of
length two (the face of `d`) other than the outer face (black or white LP by the colour of that face). -/
def LeafAt (S : PermutationSystem D) (outer marked : D → Prop) (d : D) : Prop :=
  TwoDartCycle S.left d ∧ ¬ marked d ∧ S.left (S.right d) = S.right (S.left d) ∧ ¬ outer d

/-- **The side of a bigon.** Split the map at the face `d` of length two (in the face dual, `splitParallelPetal` at
`d`: the bigon becomes two faces of length one, and a face opposite to both of its edges splits at its two corners).
A dart lies on the side of `d` when, after exchanging the two darts of the bigon, it lies in the component of
`S.right d`. When the two opposite faces coincide, the two edges of the bigon form a two-edge cut: the side of `d`
consists of the vertices on the side of the end `S.right d` of the edge of `d`, the side of `facePerm S d` of those on
the side of the end of the other edge, and the two sides are disjoint. -/
def BigonSide (S : PermutationSystem D) (d x : D) : Prop :=
  (S.faceDual.splitParallelPetal d).Connected (S.right d) (Equiv.swap d (facePerm S d) x)

/-- **BO**: a black face of length two whose two opposite faces are the outer face and whose two sides both carry a
marked vertex (the bigon separates the marks; no unmarked component is left in the outer face). -/
def OuterBigonAt (S : PermutationSystem D) (C : S.CheckerboardColouring) (outer marked : D → Prop) (d : D) :
    Prop :=
  TwoDartCycle (facePerm S) d ∧ C.faceColour d = true ∧ outer (S.right d) ∧ outer (S.right (facePerm S d)) ∧
    (∃ m, marked m ∧ BigonSide S d m) ∧ (∃ m, marked m ∧ BigonSide S (facePerm S d) m)

/-- A move of the open reduction at the dart `d` Lemma 14.5. -/
def OpenMoveAt (S : PermutationSystem D) (C : S.CheckerboardColouring) (outer marked : D → Prop) (d : D) : Prop :=
  M2At S marked d ∨ BigonAt S outer d ∨ LeafAt S outer marked d ∨ OuterBigonAt S C outer marked d

/-- **The hypotheses of the open selector**: every component has one outer face, white; the marked vertices
(constant on vertices) lie on the outer face of their component, at most two of them; every component is plane.
Black is `faceColour = true`. -/
structure OpenSelectorData (S : PermutationSystem D) (C : S.CheckerboardColouring) (outer marked : D → Prop) :
    Prop where
  outerFace : ∀ d, outer (facePerm S d) ↔ outer d
  outerWhite : ∀ d, outer d → C.faceColour d = false
  outerExists : ∀ d, ∃ e, S.Connected d e ∧ outer e
  outerUnique : ∀ d e, outer d → outer e → S.Connected d e → (facePerm S).SameCycle d e
  markedVertex : ∀ d, marked (S.left d) ↔ marked d
  markedOuter : ∀ d, marked d → ∃ e, S.left.SameCycle d e ∧ outer e
  twoMarks : ∀ a b c, marked a → marked b → marked c →
    S.left.SameCycle a b ∨ S.left.SameCycle a c ∨ S.left.SameCycle b c
  plane : S.planarEulerMeasure = 0

/-- **The open selector** (Lemma 14.5: Euler elimination, Theorem 42.1, with the marked vertices protected): in
the component of every dart there is a move. -/
def OpenSelectorTarget : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (S : PermutationSystem D) (C : S.CheckerboardColouring)
    (outer marked : D → Prop), OpenSelectorData S C outer marked →
    ∀ d₀ : D, ∃ d, S.Connected d₀ d ∧ OpenMoveAt S C outer marked d

end Selector

/-! ## The proof of the open selector -/

section Proof

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- A predicate preserved by a permutation is constant on its cycles. -/
theorem iff_of_sameCycle_of_invariant {p : Perm D} {P : D → Prop} (inv : ∀ d, P (p d) ↔ P d) {d e : D}
    (same : p.SameCycle d e) : P e ↔ P d := by
  obtain ⟨n, rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, inv, ih]

omit [Fintype D] [DecidableEq D] in
/-- A predicate preserved by both generators is constant on components. -/
theorem iff_of_connected_of_invariant {S : PermutationSystem D} {P : D → Prop}
    (invLeft : ∀ d, P (S.left d) ↔ P d) (invRight : ∀ d, P (S.right d) ↔ P d) {d e : D}
    (link : S.Connected d e) : P d ↔ P e := by
  induction link with
  | rel x y step =>
    rcases step with step | step
    · change S.left x = y at step
      rw [← step, invLeft]
    · change S.right x = y at step
      rw [← step, invRight]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

omit [Fintype D] [DecidableEq D] in
/-- A dual leaf petal (a face of length two whose two edges end at one face and bound a vertex of degree two) is a
leaf petal of the map at the same dart. -/
theorem leafMove_of_faceDual {S : PermutationSystem D} (C : S.CheckerboardColouring) {r e : D}
    (dual : S.faceDual.LeafMove r e) : S.LeafMove r e := by
  have inv := C.pairInvolutive
  obtain ⟨double, faceOutside, opposite, vertexOutside⟩ := dual
  rw [S.faceDual_face inv] at vertexOutside
  change S.left (S.right (S.right e)) = S.right ((S.left * S.right) e) at opposite
  rw [inv e] at opposite
  have back : S.left (S.left e) = e := (congrArg S.left opposite).trans double.second_to_first
  refine ⟨⟨(not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex e).symm, rfl, back⟩,
    vertexOutside, ?_, faceOutside⟩
  calc
    (S.left * S.right) e = S.right (S.right ((S.left * S.right) e)) := (inv _).symm
    _ = S.right (S.left e) := congrArg S.right opposite.symm

namespace OpenSelectorData

variable {S : PermutationSystem D} {C : S.CheckerboardColouring} {outer marked : D → Prop}

/-- The marked vertices are named by at most two darts. -/
theorem exists_markRoots (data : OpenSelectorData S C outer marked) :
    ∃ R : Finset D, R.card ≤ 2 ∧ ∀ d, marked d → ∃ r ∈ R, S.left.SameCycle d r := by
  by_cases some : ∃ a, marked a
  · obtain ⟨a, ha⟩ := some
    by_cases other : ∃ b, marked b ∧ ¬ S.left.SameCycle a b
    · obtain ⟨b, hb, apart⟩ := other
      refine ⟨{a, b}, (Finset.card_insert_le a {b}).trans (by simp), fun c hc => ?_⟩
      rcases data.twoMarks a b c ha hb hc with ab | ac | bc
      · exact absurd ab apart
      · exact ⟨a, by simp, ac.symm⟩
      · exact ⟨b, by simp, bc.symm⟩
    · refine ⟨{a}, by simp, fun c hc => ⟨a, by simp, ?_⟩⟩
      by_contra apart
      exact other ⟨c, hc, fun same => apart same.symm⟩
  · exact ⟨∅, by simp, fun c hc => absurd ⟨c, hc⟩ some⟩

/-- A vertex none of whose darts is on the outer face is unmarked. -/
theorem not_marked_of_clear (data : OpenSelectorData S C outer marked) {e : D}
    (clear : ∀ g, S.left.SameCycle e g → ¬ outer g) : ¬ marked e := fun hm => by
  obtain ⟨g, same, hg⟩ := data.markedOuter e hm
  exact clear g same hg

/-- A vertex of degree two none of whose two darts is on the outer face is unmarked. -/
theorem not_marked_of_two (data : OpenSelectorData S C outer marked) {e : D} (two : TwoDartCycle S.left e)
    (first : ¬ outer e) (second : ¬ outer (S.left e)) : ¬ marked e :=
  data.not_marked_of_clear fun g same hg => by
    rcases (TwoDartCycle.sameCycle_iff two).mp same with rfl | rfl
    · exact first hg
    · exact second hg

/-- The petal case at an oriented petal dart: the cut-off side is the side of the first mate, away from an outer
dart `r`. Its leaf disk is a leaf petal of the map; otherwise its two edges bound a disk, and the closed
selector on the cut-off part gives a configuration whose flags are all off the outer face (Lemma 14.5). -/
theorem exists_move_of_petal (data : OpenSelectorData S C outer marked) (linked : ∀ x y, S.Connected x y)
    {d r : D} (two : TwoDartCycle S.left d) (unmarked : ¬ marked d) (hr : outer r)
    (away : ¬ S.left.SameCycle d r) (parallel : S.left.SameCycle (S.right d) (S.right (S.left d)))
    (sideAway : ¬(S.splitParallelPetal d).Connected (S.right d) (Equiv.swap d (S.left d) r)) :
    ∃ e, OpenMoveAt S C outer marked e := by
  have nonOuter : ∀ w, (S.splitParallelPetal d).Connected (S.right d) w → w ≠ d → w ≠ S.left d →
      ¬ outer w := by
    intro w link hd he hw
    have fixedW : Equiv.swap d (S.left d) w = w := Equiv.swap_apply_of_ne_of_ne hd he
    have face : ((S.splitParallelPetal d).left * (S.splitParallelPetal d).right).SameCycle w
        (Equiv.swap d (S.left d) r) := by
      rw [splitParallelPetal_sameFace_iff C d, fixedW, Equiv.swap_apply_self]
      exact data.outerUnique w r hw hr (linked w r)
    exact sideAway (Relation.EqvGen.trans _ _ _ link ((S.splitParallelPetal d).connected_of_mul_sameCycle face))
  rcases splitParallelPetal_leaf_or_smaller_inside C data.plane r d two away parallel sideAway with
    leaf | ⟨E, F, I, T, root, -, ⟨colour⟩, conn, pl, embed, inside⟩
  · refine ⟨S.left d, Or.inr (Or.inr (Or.inl ⟨leaf.1, ?_, leaf.2.2.1, ?_⟩))⟩
    · rwa [data.markedVertex]
    · intro ho
      have step : (S.left * S.right) (S.left d) = S.right d := by
        rw [Equiv.Perm.mul_apply, leaf.2.2.1, two.second_to_first]
      have hright : outer (S.right d) := by
        have read := (data.outerFace (S.left d)).mpr ho
        rwa [show facePerm S (S.left d) = S.right d from step] at read
      refine nonOuter (S.right d) (Relation.EqvGen.refl _) (C.pair_fixed_point_free d) ?_ hright
      intro eq
      apply C.mate_at_differentVertex d
      rw [eq]
      exact TwoDartCycle.sameCycle_next
  · let _ : Fintype E := F
    let _ : DecidableEq E := I
    have clear : ∀ t, ¬ outer (embed.flag t) := fun t =>
      nonOuter _ (inside t).1 (inside t).2.1 (inside t).2.2
    obtain ⟨t, move | move | move⟩ := exists_checkerboardMove T colour root conn pl
    · have lifted := embed.lifts_degree_two move
      refine ⟨embed.flag t, Or.inl ⟨lifted.1, data.not_marked_of_two lifted.1 (clear t) ?_, lifted.2.2⟩⟩
      rw [← embed.vertexStep t move.2.1]
      exact clear _
    · have lifted := embed.lifts_bigon move
      exact ⟨embed.flag t, Or.inr (Or.inl ⟨lifted.1, clear t, lifted.2.2⟩)⟩
    · have lifted := embed.lifts_leaf move
      refine ⟨embed.flag t, Or.inr (Or.inr (Or.inl
        ⟨lifted.1, data.not_marked_of_two lifted.1 (clear t) ?_, lifted.2.2.1, clear t⟩))⟩
      rw [← embed.vertexStep t move.2.1]
      exact clear _

/-- The vertex case of Lemma 14.5: an unmarked vertex of degree two gives a move. -/
theorem exists_move_of_vertex (data : OpenSelectorData S C outer marked) (linked : ∀ x y, S.Connected x y)
    {d : D} (two : TwoDartCycle S.left d) (unmarked : ¬ marked d) : ∃ e, OpenMoveAt S C outer marked e := by
  by_cases parallel : S.left.SameCycle (S.right d) (S.right (S.left d))
  swap
  · exact ⟨d, Or.inl ⟨two, unmarked, parallel⟩⟩
  obtain ⟨r, hr, away⟩ : ∃ r, outer r ∧ ¬ S.left.SameCycle d r := by
    obtain ⟨o, -, ho⟩ := data.outerExists d
    by_cases at_d : S.left.SameCycle d o
    · refine ⟨facePerm S o, (data.outerFace o).mpr ho, fun same => ?_⟩
      apply C.mate_at_differentVertex o
      have toMate : S.left.SameCycle (S.right o) (facePerm S o) := TwoDartCycle.sameCycle_next
      exact (at_d.symm.trans same).trans toMate.symm
    · exact ⟨o, ho, at_d⟩
  by_cases first : (S.splitParallelPetal d).Connected (S.right d) (Equiv.swap d (S.left d) r)
  · have separate := (S.splitParallelPetal_plane_components C data.plane d two parallel).2.2
    have second : ¬(S.splitParallelPetal d).Connected (S.right (S.left d)) (Equiv.swap d (S.left d) r) :=
      fun link => separate (Relation.EqvGen.trans _ _ _ first (Relation.EqvGen.symm _ _ link))
    apply data.exists_move_of_petal linked (TwoDartCycle.next two) (by rwa [data.markedVertex]) hr
      (fun same => away (sameCycle_apply_left.mp same))
    · rw [two.second_to_first]
      exact parallel.symm
    · rw [splitParallelPetal_other_end d two, two.second_to_first, Equiv.swap_comm (S.left d) d]
      exact second
  · exact data.exists_move_of_petal linked two unmarked hr away parallel first

/-- The face petal at an oriented dart of a face `B` of length two whose opposite faces coincide in a face other
than the outer face: the same argument in the face dual, where the two edges of `B` form a two-edge cut (Lemma 14.5). -/
theorem exists_move_of_dualPetal (data : OpenSelectorData S C outer marked) (linked : ∀ x y, S.Connected x y)
    {d r : D} (two : TwoDartCycle (facePerm S) d) (bounded : ¬ outer d) (hr : outer r)
    (inner : ¬ outer (S.right d))
    (parallel : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d)))
    (sideAway : ¬(S.faceDual.splitParallelPetal d).Connected (S.right d)
      (Equiv.swap d (facePerm S d) r)) :
    ∃ e, OpenMoveAt S C outer marked e := by
  have inv := C.pairInvolutive
  have planeDual : S.faceDual.planarEulerMeasure = 0 := (S.faceDual_planarEulerMeasure inv).trans data.plane
  have twoDual : TwoDartCycle S.faceDual.left d := two
  have boundedNext : ¬ outer (facePerm S d) := fun h => bounded ((data.outerFace d).mp h)
  have innerNext : ¬ outer (S.right (facePerm S d)) := fun h =>
    inner ((iff_of_sameCycle_of_invariant data.outerFace parallel).mp h)
  have away : ¬ S.faceDual.left.SameCycle d r := fun same =>
    bounded ((iff_of_sameCycle_of_invariant data.outerFace same).mp hr)
  have rFixed : Equiv.swap d (facePerm S d) r = r :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => bounded (eq ▸ hr)) (fun eq => boundedNext (eq ▸ hr))
  let split := S.faceDual.splitParallelPetal d
  -- the outer face is a dual vertex untouched by the dual split
  have along : ∀ w, outer w → ∀ k : ℕ, split.Connected w (((facePerm S) ^ k) w) := by
    intro w hw k
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      let z := ((facePerm S) ^ k) w
      have hz : outer z :=
        (iff_of_sameCycle_of_invariant data.outerFace (⟨k, by rw [zpow_natCast]⟩ :
          (facePerm S).SameCycle w z)).mpr hw
      have rotate : split.left z = facePerm S z :=
        splitParallelPetal_rotation_other (S := S.faceDual) d twoDual z
          (fun eq => bounded (eq ▸ hz)) (fun eq => boundedNext (eq ▸ hz))
          (fun eq => inner (eq ▸ hz))
          (fun eq => innerNext ((show z = S.right (facePerm S d) from eq) ▸ hz))
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rotate))
  have nonOuter : ∀ w, split.Connected (S.right d) w → w ≠ d → w ≠ facePerm S d → ¬ outer w := by
    intro w link _ _ hw
    obtain ⟨k, hk⟩ := (data.outerUnique w r hw hr (linked w r)).exists_nat_pow_eq
    apply sideAway
    rw [rFixed]
    have reach := along w hw k
    rw [hk] at reach
    exact Relation.EqvGen.trans _ _ _ link reach
  rcases splitParallelPetal_leaf_or_smaller_inside (S := S.faceDual) C.faceDual planeDual r d twoDual away
    parallel sideAway with leaf | ⟨E, F, I, T, root, -, ⟨colour⟩, conn, pl, embed, inside⟩
  · -- the empty dual leaf disk: a vertex of degree two bounding `B` with its two darts off the outer face
    have primal := leafMove_of_faceDual C leaf
    have opposite := leaf.2.2.1
    change S.left (S.right (S.right (facePerm S d))) = S.right (facePerm S (facePerm S d)) at opposite
    rw [inv, two.second_to_first] at opposite
    refine ⟨facePerm S d, Or.inr (Or.inr (Or.inl ⟨primal.1, ?_, primal.2.2.1, boundedNext⟩))⟩
    refine data.not_marked_of_two primal.1 boundedNext ?_
    rw [opposite]
    exact inner
  · let _ : Fintype E := F
    let _ : DecidableEq E := I
    have clear : ∀ t, ¬ outer (embed.flag t) := fun t =>
      nonOuter _ (inside t).1 (inside t).2.1 (inside t).2.2
    have dualFace (x : D) : (S.faceDual.left * S.faceDual.right) x = S.left x := by
      rw [S.faceDual_face inv]
    obtain ⟨t, move | move | move⟩ := exists_checkerboardMove T colour root conn pl
    · have lifted := embed.lifts_degree_two move
      exact ⟨embed.flag t, Or.inr (Or.inl ⟨lifted.1, clear t, lifted.2.2⟩)⟩
    · have lifted := embed.lifts_bigon move
      unfold BigonMove at lifted
      rw [S.faceDual_face inv] at lifted
      refine ⟨embed.flag t, Or.inl ⟨lifted.1, data.not_marked_of_two lifted.1 (clear t) ?_, lifted.2.2⟩⟩
      rw [← dualFace, ← embed.faceStep t move.2.1]
      exact clear _
    · have lifted := leafMove_of_faceDual C (embed.lifts_leaf move)
      refine ⟨embed.flag t, Or.inr (Or.inr (Or.inl
        ⟨lifted.1, data.not_marked_of_two lifted.1 (clear t) ?_, lifted.2.2.1, clear t⟩))⟩
      rw [← dualFace, ← embed.faceStep t move.2.2.2]
      exact clear _

/-- The bigon on the outer face with an unmarked side: a black face of length two whose opposite faces are both the
outer face, the side of `d` carrying no mark. The side of `d` is cut off in the face dual away from the other
outer end `S.right (facePerm S d)`: it is a single vertex of degree two (black LP) or a smaller plane map, whose
configuration avoids the outer face and lies on the unmarked side (Lemma 14.5, with the clause of the separating
bigon). -/
theorem exists_move_of_outerPetal (data : OpenSelectorData S C outer marked) (linked : ∀ x y, S.Connected x y)
    {d : D} (two : TwoDartCycle (facePerm S) d) (bounded : ¬ outer d) (outside : outer (S.right d))
    (parallel : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d)))
    (unmarkedSide : ∀ w, BigonSide S d w → ¬ marked w) :
    ∃ e, OpenMoveAt S C outer marked e := by
  have inv := C.pairInvolutive
  have planeDual : S.faceDual.planarEulerMeasure = 0 := (S.faceDual_planarEulerMeasure inv).trans data.plane
  have twoDual : TwoDartCycle S.faceDual.left d := two
  have boundedNext : ¬ outer (facePerm S d) := fun h => bounded ((data.outerFace d).mp h)
  let r := S.right (facePerm S d)
  have hr : outer r := (iff_of_sameCycle_of_invariant data.outerFace parallel).mpr outside
  have away : ¬ S.faceDual.left.SameCycle d r := fun same =>
    bounded ((iff_of_sameCycle_of_invariant data.outerFace same).mp hr)
  have rFixed : Equiv.swap d (facePerm S d) r = r :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => bounded (eq ▸ hr)) (fun eq => boundedNext (eq ▸ hr))
  have sideAway : ¬(S.faceDual.splitParallelPetal d).Connected (S.right d) (Equiv.swap d (facePerm S d) r) := by
    rw [rFixed]
    exact (S.faceDual.splitParallelPetal_plane_components C.faceDual planeDual d twoDual parallel).2.2
  have offOuter : ∀ w, ¬ (facePerm S).SameCycle w r → ¬ outer w := fun w apart hw =>
    apart (data.outerUnique w r hw hr (linked w r))
  rcases splitParallelPetal_leaf_or_smaller_inside (S := S.faceDual) C.faceDual planeDual r d twoDual away
    parallel sideAway with leaf | ⟨E, F, I, T, root, -, ⟨colour⟩, conn, pl, embed, inside⟩
  · -- the side is the single vertex of `facePerm S d`, of degree two, bounding the bigon
    have primal := leafMove_of_faceDual C leaf
    refine ⟨facePerm S d, Or.inr (Or.inr (Or.inl ⟨primal.1, ?_, primal.2.2.1, boundedNext⟩))⟩
    apply unmarkedSide
    change (S.faceDual.splitParallelPetal d).Connected (S.right d)
      (Equiv.swap d (facePerm S d) (facePerm S d))
    rw [Equiv.swap_apply_right]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
  · let _ : Fintype E := F
    let _ : DecidableEq E := I
    have unmarkedFlag : ∀ t, ¬ marked (embed.flag t) := fun t => by
      apply unmarkedSide
      change (S.faceDual.splitParallelPetal d).Connected (S.right d)
        (Equiv.swap d (facePerm S d) (embed.flag t))
      have second : embed.flag t ≠ facePerm S d := (inside t).2.2
      rw [Equiv.swap_apply_of_ne_of_ne (inside t).2.1 second]
      exact (inside t).1
    obtain ⟨t, move | move | move⟩ := exists_checkerboardMove T colour root conn pl
    · have lifted := embed.lifts_degree_two move
      exact ⟨embed.flag t, Or.inr (Or.inl ⟨lifted.1, offOuter _ lifted.2.1, lifted.2.2⟩)⟩
    · have lifted := embed.lifts_bigon move
      unfold BigonMove at lifted
      rw [S.faceDual_face inv] at lifted
      exact ⟨embed.flag t, Or.inl ⟨lifted.1, unmarkedFlag t, lifted.2.2⟩⟩
    · have dualLeaf := embed.lifts_leaf move
      have lifted := leafMove_of_faceDual C dualLeaf
      exact ⟨embed.flag t, Or.inr (Or.inr (Or.inl
        ⟨lifted.1, unmarkedFlag t, lifted.2.2.1, offOuter _ dualLeaf.2.1⟩))⟩

/-- The face case of Lemma 14.5: a face of length two other than the outer face gives a move. -/
theorem exists_move_of_face (data : OpenSelectorData S C outer marked) (linked : ∀ x y, S.Connected x y)
    {d : D} (two : TwoDartCycle (facePerm S) d) (bounded : ¬ outer d) : ∃ e, OpenMoveAt S C outer marked e := by
  by_cases parallel : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d))
  swap
  · exact ⟨d, Or.inr (Or.inl ⟨two, bounded, parallel⟩)⟩
  by_cases outside : outer (S.right d)
  · have outsideNext : outer (S.right (facePerm S d)) :=
      (iff_of_sameCycle_of_invariant data.outerFace parallel).mpr outside
    by_cases sideA : ∃ m, marked m ∧ BigonSide S d m
    · by_cases sideB : ∃ m, marked m ∧ BigonSide S (facePerm S d) m
      · refine ⟨d, Or.inr (Or.inr (Or.inr ⟨two, ?_, outside, outsideNext, sideA, sideB⟩))⟩
        have white := data.outerWhite _ outside
        rw [C.colourAcrossEdge] at white
        cases bit : C.faceColour d <;> simp_all
      · apply data.exists_move_of_outerPetal linked (TwoDartCycle.next two)
          (fun h => bounded ((data.outerFace d).mp h)) outsideNext
        · rw [two.second_to_first]
          exact parallel.symm
        · exact fun w side hw => sideB ⟨w, hw, side⟩
    · exact data.exists_move_of_outerPetal linked two bounded outside parallel
        fun w side hw => sideA ⟨w, hw, side⟩
  obtain ⟨r, -, hr⟩ := data.outerExists d
  have inv := C.pairInvolutive
  have planeDual : S.faceDual.planarEulerMeasure = 0 := (S.faceDual_planarEulerMeasure inv).trans data.plane
  have twoDual : TwoDartCycle S.faceDual.left d := two
  by_cases first : (S.faceDual.splitParallelPetal d).Connected (S.right d) (Equiv.swap d (facePerm S d) r)
  · have separate := (S.faceDual.splitParallelPetal_plane_components C.faceDual planeDual d twoDual
      parallel).2.2
    have second : ¬(S.faceDual.splitParallelPetal d).Connected (S.right (facePerm S d))
        (Equiv.swap d (facePerm S d) r) :=
      fun link => separate (Relation.EqvGen.trans _ _ _ first (Relation.EqvGen.symm _ _ link))
    apply data.exists_move_of_dualPetal linked (TwoDartCycle.next two)
      (fun h => bounded ((data.outerFace d).mp h)) hr
      (fun h => outside ((iff_of_sameCycle_of_invariant data.outerFace parallel).mp h))
    · rw [two.second_to_first]
      exact parallel.symm
    · rw [show S.faceDual.splitParallelPetal (facePerm S d) = S.faceDual.splitParallelPetal d from
          splitParallelPetal_other_end (S := S.faceDual) d twoDual,
        two.second_to_first, Equiv.swap_comm (facePerm S d) d]
      exact second
  · exact data.exists_move_of_dualPetal linked two bounded hr outside parallel first

/-- **The open selector on a connected map** (Lemma 14.5). -/
theorem exists_move_of_connected (data : OpenSelectorData S C outer marked) (count : S.componentCount = 1)
    (linked : ∀ x y, S.Connected x y) (d₀ : D) : ∃ d, OpenMoveAt S C outer marked d := by
  obtain ⟨o, -, ho⟩ := data.outerExists d₀
  obtain ⟨R, hR, markRoots⟩ := data.exists_markRoots
  rcases exists_twoDartCycle_off S C count data.plane R {o} hR (by simp) with
    ⟨d, two, off⟩ | ⟨d, two, off⟩
  · refine data.exists_move_of_vertex linked two fun hm => ?_
    obtain ⟨r, hr, same⟩ := markRoots d hm
    exact off r hr same
  · exact data.exists_move_of_face linked two fun hd =>
      off o (by simp) (data.outerUnique d o hd ho (linked d o))

end OpenSelectorData

/-! ### Restriction to the component of a dart -/

section Restriction

open scoped Classical

variable {S : PermutationSystem D}

/-- The checkerboard colouring of one component, read at the original darts. -/
def componentColouring (C : S.CheckerboardColouring) (c : S.ComponentQuotient) :
    (S.componentSystem c).CheckerboardColouring where
  shore x := C.shore x.val
  faceColour x := C.faceColour x.val
  pairInvolutive := S.componentRight_involutive c C.pairInvolutive
  shoreAtVertex x := C.shoreAtVertex x.val
  shoreAcrossEdge x := C.shoreAcrossEdge x.val
  colourAtFace x := C.colourAtFace x.val
  colourAcrossEdge x := C.colourAcrossEdge x.val

omit [Fintype D] [DecidableEq D] in
/-- A two-dart cycle of a restricted permutation is one of the original permutation. -/
theorem twoDartCycle_val {P : D → Prop} {p : Perm D} (h : ∀ x, P (p x) ↔ P x) {x : Subtype P}
    (two : TwoDartCycle (p.subtypePerm h) x) : TwoDartCycle p x.val :=
  ⟨fun eq => two.distinct (Subtype.ext eq), rfl, congrArg Subtype.val two.second_to_first⟩

variable {C : S.CheckerboardColouring} {outer marked : D → Prop}

/-- The open selector data of one component. -/
theorem OpenSelectorData.restrictComponent (data : OpenSelectorData S C outer marked) (seed : D) :
    OpenSelectorData (S.componentSystem (Quotient.mk _ seed)) (componentColouring C (Quotient.mk _ seed))
      (fun x => outer x.val) (fun x => marked x.val) where
  outerFace x := data.outerFace x.val
  outerWhite x := data.outerWhite x.val
  outerExists x := by
    obtain ⟨e, link, he⟩ := data.outerExists x.val
    have mem : (Quotient.mk _ e : S.ComponentQuotient) = Quotient.mk _ seed :=
      (Quotient.sound link).symm.trans x.prop
    exact ⟨⟨e, mem⟩, S.componentSystem_connected seed x ⟨e, mem⟩, he⟩
  outerUnique x y hx hy _ := (S.componentSystem_face_iff _ x y).mpr
    (data.outerUnique x.val y.val hx hy (Quotient.exact (x.prop.trans y.prop.symm)))
  markedVertex x := data.markedVertex x.val
  markedOuter x hx := by
    obtain ⟨e, same, he⟩ := data.markedOuter x.val hx
    have mem : (Quotient.mk _ e : S.ComponentQuotient) = Quotient.mk _ seed :=
      (Quotient.sound (S.connected_of_left_sameCycle same)).symm.trans x.prop
    exact ⟨⟨e, mem⟩, (S.componentSystem_vertex_iff _ x ⟨e, mem⟩).mpr same, he⟩
  twoMarks a b c ha hb hc := by
    simp only [S.componentSystem_vertex_iff]
    exact data.twoMarks a.val b.val c.val ha hb hc
  plane := S.componentSystem_planar _ C.pairInvolutive C.pair_fixed_point_free data.plane

omit [Fintype D] [DecidableEq D] in
/-- Generated connectivity along a map commuting with both generators. -/
theorem connected_map_of_commute {E : Type} {T : PermutationSystem E} {S' : PermutationSystem D} (f : E → D)
    (hl : ∀ u, f (T.left u) = S'.left (f u)) (hr : ∀ u, f (T.right u) = S'.right (f u)) {u v : E}
    (link : T.Connected u v) : S'.Connected (f u) (f v) := by
  induction link with
  | rel x y step =>
    rcases step with step | step
    · change T.left x = y at step
      exact Relation.EqvGen.rel _ _ (Or.inl (show S'.left (f x) = f y by rw [← hl, step]))
    · change T.right x = y at step
      exact Relation.EqvGen.rel _ _ (Or.inr (show S'.right (f x) = f y by rw [← hr, step]))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

omit [Fintype D] in
/-- The split at a bigon commutes with an injective map commuting with both generators. -/
theorem splitParallelPetal_faceDual_left_map {E : Type} [DecidableEq E] {T : PermutationSystem E}
    {S' : PermutationSystem D} {f : E → D} (inj : Function.Injective f)
    (hl : ∀ u, f (T.left u) = S'.left (f u)) (hr : ∀ u, f (T.right u) = S'.right (f u)) (x u : E) :
    f ((T.faceDual.splitParallelPetal x).left u) = (S'.faceDual.splitParallelPetal (f x)).left (f u) := by
  simp only [splitParallelPetal, swapLeft, faceDual, Equiv.Perm.mul_apply, ← inj.swap_apply, hl, hr]

omit [Fintype D] in
/-- The side of a bigon along an injective map commuting with both generators. -/
theorem bigonSide_map {E : Type} [DecidableEq E] {T : PermutationSystem E} {S' : PermutationSystem D}
    {f : E → D} (inj : Function.Injective f)
    (hl : ∀ u, f (T.left u) = S'.left (f u)) (hr : ∀ u, f (T.right u) = S'.right (f u)) {x m : E}
    (side : BigonSide T x m) : BigonSide S' (f x) (f m) := by
  have mapped := connected_map_of_commute (T := T.faceDual.splitParallelPetal x)
    (S' := S'.faceDual.splitParallelPetal (f x)) f (splitParallelPetal_faceDual_left_map inj hl hr x)
    (fun u => hr u) side
  have face : f (facePerm T x) = facePerm S' (f x) := by
    simp only [facePerm, Equiv.Perm.mul_apply, hl, hr]
  unfold BigonSide
  rwa [hr, ← inj.swap_apply, face] at mapped

omit [Fintype D] in
/-- The side of a bigon of one component is read at the original darts. -/
theorem bigonSide_val (c : S.ComponentQuotient) {x m : S.ComponentDarts c}
    (side : BigonSide (S.componentSystem c) x m) : BigonSide S x.val m.val :=
  bigonSide_map (T := S.componentSystem c) (S' := S) Subtype.val_injective (fun _ => rfl) (fun _ => rfl) side

omit [Fintype D] in
/-- A move of one component is a move of the map at the same dart. -/
theorem openMoveAt_val (c : S.ComponentQuotient) {x : S.ComponentDarts c}
    (move : OpenMoveAt (S.componentSystem c) (componentColouring C c) (fun x => outer x.val)
      (fun x => marked x.val) x) :
    OpenMoveAt S C outer marked x.val := by
  have vertex := S.componentSystem_vertex_iff c
  have face := S.componentSystem_face_iff c
  rcases move with ⟨two, unmarked, apart⟩ | ⟨two, bounded, apart⟩ | ⟨two, unmarked, petal, bounded⟩ |
    ⟨two, black, first, second, ⟨m, hm, sm⟩, ⟨m', hm', sm'⟩⟩
  · exact Or.inl ⟨twoDartCycle_val (S.component_left_iff c) two, unmarked,
      fun same => apart ((vertex _ _).mpr same)⟩
  · refine Or.inr (Or.inl ⟨?_, bounded, fun same => apart ((face _ _).mpr same)⟩)
    change TwoDartCycle ((S.left.subtypePerm (S.component_left_iff c)) *
      (S.right.subtypePerm (S.component_right_iff c))) x at two
    rw [Equiv.Perm.subtypePerm_mul] at two
    exact twoDartCycle_val _ two
  · exact Or.inr (Or.inr (Or.inl ⟨twoDartCycle_val (S.component_left_iff c) two, unmarked,
      congrArg Subtype.val petal, bounded⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨?_, black, first, second, ⟨m.val, hm, bigonSide_val c sm⟩,
      ⟨m'.val, hm', bigonSide_val c sm'⟩⟩))
    change TwoDartCycle ((S.left.subtypePerm (S.component_left_iff c)) *
      (S.right.subtypePerm (S.component_right_iff c))) x at two
    rw [Equiv.Perm.subtypePerm_mul] at two
    exact twoDartCycle_val _ two

end Restriction

/-- **The open selector** (Lemma 14.5, Euler elimination with the marked vertices protected): in
the component of every dart of a plane checkerboard map with a white outer face per component and at most two
marked vertices on it, some move of the open reduction exists. -/
theorem openSelector : OpenSelectorTarget := by
  classical
  intro D _ _ S C outer marked data d₀
  let c : S.ComponentQuotient := Quotient.mk _ d₀
  obtain ⟨x, move⟩ := (data.restrictComponent d₀).exists_move_of_connected (S.componentSystem_count d₀)
    (S.componentSystem_connected d₀) ⟨d₀, rfl⟩
  exact ⟨x.val, Quotient.exact x.prop.symm, openMoveAt_val c move⟩

/-! ### No terminal white petal -/

/-- **A white leaf petal is not terminal** (Lemma 14.11, the unshaded leaf with repeated host): in a map
whose outer faces are white, the hub of a white leaf petal has a dart other than the two ends of the petal, so the
white petal never detaches its host. In the black case the hub may have degree two (the component is a digon whose
white face is the outer face). -/
theorem LeafAt.hub_moved_of_white {S : PermutationSystem D} {C : S.CheckerboardColouring}
    {outer marked : D → Prop} (data : OpenSelectorData S C outer marked) {d : D}
    (leaf : LeafAt S outer marked d) (white : C.faceColour d = false) :
    S.left (S.right (S.left d)) ≠ S.right d := by
  intro hub
  obtain ⟨two, -, petal, bounded⟩ := leaf
  let P : D → Prop := fun z => z = d ∨ z = S.left d ∨ z = S.right d ∨ z = S.right (S.left d)
  have inv := C.pairInvolutive
  have back : S.left (S.left d) = d := two.second_to_first
  have invLeft : ∀ z, P (S.left z) ↔ P z := by
    intro z
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl (S.left.injective (h.trans back.symm)))
      · exact Or.inl (S.left.injective h)
      · exact Or.inr (Or.inr (Or.inr (S.left.injective (h.trans hub.symm))))
      · exact Or.inr (Or.inr (Or.inl (S.left.injective (h.trans petal.symm))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl back
      · exact Or.inr (Or.inr (Or.inr petal))
      · exact Or.inr (Or.inr (Or.inl hub))
  have invRight : ∀ z, P (S.right z) ↔ P z := by
    intro z
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl ((inv z).symm.trans (congrArg S.right h))))
      · exact Or.inr (Or.inr (Or.inr ((inv z).symm.trans (congrArg S.right h))))
      · exact Or.inl ((inv z).symm.trans ((congrArg S.right h).trans (inv d)))
      · exact Or.inr (Or.inl ((inv z).symm.trans ((congrArg S.right h).trans (inv (S.left d)))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (inv d)
      · exact Or.inr (Or.inl (inv (S.left d)))
  obtain ⟨e, link, he⟩ := data.outerExists d
  have member : P e := (iff_of_connected_of_invariant invLeft invRight link).mp (Or.inl rfl)
  have faceD : (facePerm S) d = S.right (S.left d) := petal
  have faceNext : (facePerm S) (S.right (S.left d)) = d := by
    change S.left (S.right (S.right (S.left d))) = d
    rw [inv, back]
  rcases member with rfl | rfl | rfl | rfl
  · exact bounded he
  · have black := C.colour_at_next_vertex d
    rw [white, data.outerWhite _ he] at black
    exact Bool.false_ne_true black
  · have black : C.faceColour (S.right d) = true := by rw [C.colourAcrossEdge, white]; rfl
    rw [data.outerWhite _ he] at black
    exact Bool.false_ne_true black
  · apply bounded
    rw [← faceNext]
    exact (data.outerFace _).mpr he

end Proof

end SymPlGH.Decision.Even.Open
