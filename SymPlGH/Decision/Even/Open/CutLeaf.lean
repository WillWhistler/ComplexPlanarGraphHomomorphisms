module

public import SymPlGH.Decision.Even.Open.Cut
public import SymPlGH.Source.Checkerboard.CheckerboardLeafSplice
public import SymPlGH.Source.Checkerboard.CheckerboardLeafReturns

/-!
# The cut of LP

Lemmas 14.9 and 14.11 and Theorem 42.1 (the shaded leaf, and the unshaded leaf with repeated host): at an
unmarked vertex `u` of degree two whose two edges end at the hub and bound the face of
`d` of length two, `u` and its two edges are deleted. The darts `d`, `S.left d` of `u` and their mates
`S.right d`, `S.right (S.left d)` at the hub are removed; the rotation after the move bridges the gap at the hub
(`LeafAt.cut_left`), vertices and faces keep their relations (`LeafAt.cut_vertex_iff`, `LeafAt.cut_face_iff`), and the
outer face and the marks are the old ones. This is `LeafCut.after`. When the hub has no third dart
(`S.left (S.right (S.left d)) = S.right d`) the component of `u` is a digon and disappears entirely; with a white outer
face this happens only at a black petal (`LeafAt.hub_moved_of_white`). The hypotheses of the open selector hold after
the move in both cases (`LeafAt.cut_data`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {outer marked : D → Prop} {d : D}

namespace LeafAt

/-- The leaf cut at a leaf petal (its protected root is the mate of `d`). -/
def leafCut (C : S.CheckerboardColouring) (move : LeafAt S outer marked d) : S.LeafCut :=
  ⟨C, S.right d, d, ⟨move.1, C.mate_at_differentVertex d, move.2.2.1, C.faceDual.mate_at_differentVertex d⟩⟩

/-- **The map after LP** on the surviving darts. -/
def cut (C : S.CheckerboardColouring) (move : LeafAt S outer marked d) : OpenCut S C where
  Dart := (move.leafCut C).Survivor
  map := (move.leafCut C).after
  colouring := (move.leafCut C).afterColouring
  flag := (move.leafCut C).origin
  mate := (move.leafCut C).origin_after_right
  shore _ := rfl
  faceColour _ := rfl
  card := (move.leafCut C).card_survivor_add_four

variable (C : S.CheckerboardColouring) (move : LeafAt S outer marked d)

/-- The surviving darts are the darts other than the two darts of the leaf vertex and their mates. -/
theorem cut_flag_iff (x : D) :
    (∃ e, (move.cut C).flag e = x) ↔
      x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d) := by
  let M := move.leafCut C
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨M.origin_ne_dart e, M.origin_ne_next e, M.origin_ne_firstMate e, M.origin_ne_secondMate e⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have keep : x ∉ M.erased := by
      simp only [LeafCut.erased, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨M.survivorEquiv.symm ⟨x, keep⟩, rfl⟩

/-- **The rotation after LP**: the old successor, except that the gap of the first removed mate at the hub is
bridged to the successor of the second. -/
theorem cut_left (e : (move.cut C).Dart) :
    (move.cut C).flag ((move.cut C).map.left e) =
      if S.left ((move.cut C).flag e) = S.right d then S.left (S.right (S.left d))
      else S.left ((move.cut C).flag e) :=
  (move.leafCut C).origin_after_left e

/-- The rotation after LP is the first return of the rotation rewired at the attachment edge. -/
theorem cut_left_firstReturn :
    FirstReturnOnEmbedding (S.left * swap (S.right d) d) (move.cut C).map.left (move.cut C).flag :=
  (move.leafCut C).left_firstReturn

/-- The face permutation after LP is the first return of the face permutation rewired at the other edge. -/
theorem cut_face_firstReturn :
    FirstReturnOnEmbedding ((S.left * S.right) * swap (S.right (S.left d)) (S.left d))
      (facePerm (move.cut C).map) (move.cut C).flag :=
  (move.leafCut C).face_firstReturn

/-- The vertices after LP are the old ones. -/
theorem cut_vertex_iff (e f : (move.cut C).Dart) :
    (move.cut C).map.left.SameCycle e f ↔ S.left.SameCycle ((move.cut C).flag e) ((move.cut C).flag f) :=
  (move.leafCut C).vertexSameCycle_after e f

omit [Fintype D] [DecidableEq D] in
/-- The walks beside the petal: the face of `d` is the petal face `{d, S.right (S.left d)}`, and the other face at
`u` runs from the first mate through `S.left d` to the next dart of the hub. -/
theorem walks (C : S.CheckerboardColouring) (move : LeafAt S outer marked d) :
    (facePerm S) d = S.right (S.left d) ∧ (facePerm S) (S.right d) = S.left d ∧
      (facePerm S) (S.left d) = S.left (S.right (S.left d)) := by
  refine ⟨move.2.2.1, ?_, rfl⟩
  change S.left (S.right (S.right d)) = S.left d
  rw [C.pairInvolutive d]

/-- **The faces after LP are the old ones.** -/
theorem cut_face_iff (e f : (move.cut C).Dart) :
    (facePerm (move.cut C).map).SameCycle e f ↔
      (facePerm S).SameCycle ((move.cut C).flag e) ((move.cut C).flag f) := by
  let M := move.leafCut C
  by_cases moved : M.afterDisk.left M.attachment ≠ M.attachment
  · exact M.faceSameCycle_after moved e f
  · -- the hub has degree two: no surviving face passes the removed corner
    have fixed : M.afterDisk.left M.attachment = M.attachment := not_not.mp moved
    have hub : S.left (S.right (S.left d)) = S.right d :=
      M.attachment_next.symm.trans (congrArg Subtype.val fixed)
    have plain : ∀ z : (move.cut C).Dart,
        (move.cut C).flag ((facePerm (move.cut C).map) z) = (facePerm S) ((move.cut C).flag z) := by
      intro z
      have read := M.origin_after_face z
      change (move.cut C).flag ((facePerm (move.cut C).map) z) = _ at read
      have notHit : (S.left * S.right) (M.origin z) ≠ M.firstMate := by
        intro hit
        apply M.origin_ne_next z
        apply (facePerm S).injective
        change (facePerm S) (M.origin z) = (facePerm S) (S.left d)
        rw [hit]
        have := (walks C move).2.2
        rw [hub] at this
        exact this.symm
      rw [read, LeafCut.spliceTarget, ite_eq_right notHit]
      rfl
    have iterate : ∀ n : ℕ, (move.cut C).flag (((facePerm (move.cut C).map) ^ n) e) =
        ((facePerm S) ^ n) ((move.cut C).flag e) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, plain, ih, pow_succ']
        rfl
    constructor
    · intro same
      obtain ⟨k, hk⟩ := same.exists_nat_pow_eq
      exact ⟨k, by rw [zpow_natCast, ← iterate, hk]⟩
    · intro same
      obtain ⟨k, hk⟩ := same.exists_nat_pow_eq
      exact ⟨k, by rw [zpow_natCast]; exact (move.cut C).flag.injective (by rw [iterate, hk])⟩

/-- The map after LP is plane, also when the hub has no third dart and the digon disappears. -/
theorem cut_plane (plane : S.planarEulerMeasure = 0) : (move.cut C).map.planarEulerMeasure = 0 := by
  let M := move.leafCut C
  by_cases moved : M.afterDisk.left M.attachment ≠ M.attachment
  · exact (M.after_plane_count_of_moved plane moved).1
  · have fixed : M.afterDisk.left M.attachment = M.attachment := not_not.mp moved
    have start := M.afterDisk_plane_count plane
    have same := M.afterDisk.contractNonloopEdge_eq_erasePairedEdge_of_second_fixed
      M.attachment M.tip M.attachment_ne_tip M.tip_fixed
    have size : Fintype.card M.Survivor + 2 = Fintype.card M.Intermediate :=
      card_pairSurvivor_add_two M.attachment M.tip M.attachment_ne_tip
    have edges : Fintype.card M.Survivor / 2 + 1 = Fintype.card M.Intermediate / 2 := by omega
    have measure := M.afterDisk.contractNonloopEdge_eulerMeasure_of_isolated M.attachment M.tip
      M.attachment_ne_tip M.attachment_paired M.afterDisk_involutive fixed M.tip_fixed
      (Fintype.card M.Intermediate / 2) (Fintype.card M.Survivor / 2) edges
    rw [same] at measure
    change M.after.planarEulerMeasure = M.afterDisk.planarEulerMeasure at measure
    exact measure.trans start.1

/-- The surviving dart at an original address that is not removed. -/
def survivor (x : D) (keep : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) :
    (move.cut C).Dart :=
  Classical.choose ((move.cut_flag_iff C x).mpr keep)

/-- A dart kept by the leaf cut keeps its flag. -/
theorem flag_survivor (x : D) (keep : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) :
    (move.cut C).flag (move.survivor C x keep) = x :=
  Classical.choose_spec ((move.cut_flag_iff C x).mpr keep)

/-- **The hypotheses of the open selector after LP**, with the outer face and the marks transported. -/
theorem cut_data (data : OpenSelectorData S C outer marked) :
    OpenSelectorData (move.cut C).map (move.cut C).colouring ((move.cut C).outerOf outer)
      ((move.cut C).MarkedOf marked) := by
  let K := move.cut C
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
    fun e f h => (move.cut_vertex_iff C e f).mpr h
  have step : ∀ e, S.Connected (K.flag e) (K.flag (K.map.left e)) := fun e =>
    S.connected_of_left_sameCycle ((move.cut_vertex_iff C e (K.map.left e)).mp TwoDartCycle.sameCycle_next)
  have outerSame := K.outerSame_of_face data step fun e f h => (move.cut_face_iff C e f).mpr h
  have w := walks C move
  have back : S.left (S.left d) = d := move.1.second_to_first
  have hubNext : S.left (S.right d) = S.right (S.left d) := move.2.2.1
  have petalBounded : ¬ outer (S.right (S.left d)) := fun h =>
    move.2.2.2 ((data.outerFace d).mp (by rw [w.1]; exact h))
  have atU : ∀ x, S.left.SameCycle x d → x = d ∨ x = S.left d := fun x same =>
    (TwoDartCycle.sameCycle_iff move.1).mp same.symm
  have notU : ∀ e : K.Dart, ¬ S.left.SameCycle (K.flag e) d := fun e same =>
    (atU _ same).elim (keepOf e).1 (keepOf e).2.1
  have hubPair : S.left.SameCycle (S.right d) (S.right (S.left d)) := hubNext ▸ TwoDartCycle.sameCycle_next
  have mateKeep : ∀ x, (x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) →
      (S.right x ≠ d ∧ S.right x ≠ S.left d ∧ S.right x ≠ S.right d ∧ S.right x ≠ S.right (S.left d)) := by
    rintro x ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨fun h => h₃ ?_, fun h => h₄ ?_, fun h => h₁ ?_, fun h => h₂ ?_⟩
    · rw [← h, C.pairInvolutive]
    · rw [← h, C.pairInvolutive]
    · rw [← C.pairInvolutive x, h, C.pairInvolutive]
    · rw [← C.pairInvolutive x, h, C.pairInvolutive]
  have markGood : ∀ e g, S.left.SameCycle (K.flag e) g → outer g →
      (g ≠ d ∧ g ≠ S.left d ∧ g ≠ S.right d ∧ g ≠ S.right (S.left d)) →
      ∃ f, K.map.left.SameCycle e f ∧ K.outerOf outer f := fun e g same hg keep =>
    ⟨move.survivor C g keep, vertex _ _ (by rw [move.flag_survivor C]; exact same), _, SameCycle.refl _ _,
      by rw [move.flag_survivor C]; exact hg⟩
  by_cases hub : S.left (S.right (S.left d)) = S.right d
  · -- the hub has degree two: the removed darts form a whole component
    let isE : D → Prop := fun x => x = d ∨ x = S.left d ∨ x = S.right d ∨ x = S.right (S.left d)
    have invLeft : ∀ x, isE (S.left x) ↔ isE x := by
      intro x
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl (S.left.injective (h.trans back.symm)))
        · exact Or.inl (S.left.injective h)
        · exact Or.inr (Or.inr (Or.inr (S.left.injective (h.trans hub.symm))))
        · exact Or.inr (Or.inr (Or.inl (S.left.injective (h.trans hubNext.symm))))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl back
        · exact Or.inr (Or.inr (Or.inr hubNext))
        · exact Or.inr (Or.inr (Or.inl hub))
    have invRight : ∀ x, isE (S.right x) ↔ isE x := by
      intro x
      have inv := C.pairInvolutive
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl ((inv x).symm.trans (congrArg S.right h))))
        · exact Or.inr (Or.inr (Or.inr ((inv x).symm.trans (congrArg S.right h))))
        · exact Or.inl ((inv x).symm.trans ((congrArg S.right h).trans (inv d)))
        · exact Or.inr (Or.inl ((inv x).symm.trans ((congrArg S.right h).trans (inv (S.left d)))))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl (inv d)
        · exact Or.inr (Or.inl (inv (S.left d)))
    have notE : ∀ e : K.Dart, ¬ isE (K.flag e) := fun e h => by
      rcases h with h | h | h | h
      · exact (keepOf e).1 h
      · exact (keepOf e).2.1 h
      · exact (keepOf e).2.2.1 h
      · exact (keepOf e).2.2.2 h
    have keepOfNotE : ∀ x, ¬ isE x → (x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) :=
      fun x h => ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr (Or.inl h')),
        fun h' => h (Or.inr (Or.inr (Or.inl h'))), fun h' => h (Or.inr (Or.inr (Or.inr h')))⟩
    refine K.data_of data vertex outerSame ?_ ?_ (move.cut_plane C data.plane)
    · intro e
      obtain ⟨o, link, ho⟩ := data.outerExists (K.flag e)
      have oKeep : ¬ isE o := fun h =>
        notE e ((iff_of_connected_of_invariant invLeft invRight link).mpr h)
      let rep : D → K.Dart := fun x => if h : ¬ isE x then move.survivor C x (keepOfNotE x h) else e
      have repKeep : ∀ x (h : ¬ isE x), K.flag (rep x) = x := fun x h => by
        simp only [rep, dite_eq_left h]
        exact move.flag_survivor C x _
      have self : ∀ f, rep (K.flag f) = f := fun f => K.flag.injective (repKeep _ (notE f))
      have repStep : ∀ x y, S.Step x y → K.map.Connected (rep x) (rep y) := by
        intro x y st
        by_cases hx : isE x
        · have hy : isE y := by
            rcases st with st | st
            · exact st ▸ (invLeft x).mpr hx
            · exact st ▸ (invRight x).mpr hx
          simp only [rep, dite_eq_right (not_not.mpr hx), dite_eq_right (not_not.mpr hy)]
          exact Relation.EqvGen.refl _
        · rcases st with st | st
          · change S.left x = y at st
            have hy : ¬ isE y := fun h => hx ((invLeft x).mp (st ▸ h))
            apply K.map.connected_of_left_sameCycle
            apply vertex
            rw [repKeep x hx, repKeep y hy, ← st]
            exact TwoDartCycle.sameCycle_next
          · change S.right x = y at st
            have hy : ¬ isE y := fun h => hx ((invRight x).mp (st ▸ h))
            refine Relation.EqvGen.rel _ _ (Or.inr ?_)
            change K.map.right (rep x) = rep y
            apply K.flag.injective
            rw [K.mate, repKeep x hx, repKeep y hy, st]
      refine ⟨rep o, ?_, by rw [repKeep o oKeep]; exact ho⟩
      have joined := K.connected_of_rep rep repStep link
      rwa [self] at joined
    · intro e hm
      obtain ⟨g, same, hg⟩ := data.markedOuter (K.flag e) hm
      have gKeep : ¬ isE g := fun h =>
        notE e ((iff_of_connected_of_invariant invLeft invRight (S.connected_of_left_sameCycle same)).mpr h)
      exact markGood e g same hg (keepOfNotE g gKeep)
  · -- the hub keeps a third dart: the removed darts at the hub are represented by it
    let n := S.left (S.right (S.left d))
    have hubN : S.left.SameCycle (S.right (S.left d)) n := TwoDartCycle.sameCycle_next
    have uPair : S.left.SameCycle d (S.left d) := TwoDartCycle.sameCycle_next
    have nKeep : n ≠ d ∧ n ≠ S.left d ∧ n ≠ S.right d ∧ n ≠ S.right (S.left d) := by
      refine ⟨fun h => ?_, fun h => ?_, hub, not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex _⟩
      · apply C.mate_at_differentVertex (S.left d)
        have reach := hubN
        rw [show n = d from h] at reach
        exact (uPair.symm.trans reach.symm)
      · apply C.mate_at_differentVertex (S.left d)
        have reach := hubN
        rw [show n = S.left d from h] at reach
        exact reach.symm
    let anchor := move.survivor C n nKeep
    have flagAnchor : K.flag anchor = n := move.flag_survivor C n nKeep
    have outerN : ∀ o, (o = S.right d ∨ o = S.left d) → outer o →
        S.Connected o n ∧ outer n := by
      have fromU : S.Connected (S.left d) n ∧ (outer (S.left d) → outer n) := by
        refine ⟨S.connected_of_mul_sameCycle ?_, fun h => ?_⟩
        · rw [show n = (facePerm S) (S.left d) from w.2.2.symm]
          exact TwoDartCycle.sameCycle_next
        · rw [show n = (facePerm S) (S.left d) from w.2.2.symm]
          exact (data.outerFace _).mpr h
      have to_u : S.Connected (S.right d) (S.left d) ∧ (outer (S.right d) → outer (S.left d)) := by
        refine ⟨S.connected_of_mul_sameCycle ?_, fun h => ?_⟩
        · rw [← w.2.1]
          exact TwoDartCycle.sameCycle_next
        · rw [← w.2.1]
          exact (data.outerFace _).mpr h
      rintro o (rfl | rfl) ho
      · exact ⟨Relation.EqvGen.trans _ _ _ to_u.1 fromU.1, fromU.2 (to_u.2 ho)⟩
      · exact ⟨fromU.1, fromU.2 ho⟩
    let rep : D → K.Dart := fun x =>
      if h : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d) then move.survivor C x h
      else anchor
    have repKeep : ∀ x (h : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)),
        K.flag (rep x) = x := fun x h => by
      simp only [rep, dite_eq_left h]
      exact move.flag_survivor C x h
    have repRemoved : ∀ x, ¬(x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) →
        rep x = anchor := fun x h => by
      simp only [rep, dite_eq_right h]
    have self : ∀ f, rep (K.flag f) = f := fun f => K.flag.injective (repKeep _ (keepOf f))
    -- every original dart away from the leaf vertex is represented at its own vertex
    have repVertex : ∀ x, ¬ S.left.SameCycle x d → S.left.SameCycle (K.flag (rep x)) x := by
      intro x away
      by_cases h : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)
      · rw [repKeep x h]
      · rw [repRemoved x h, flagAnchor]
        rcases removed x h with rfl | rfl | rfl | rfl
        · exact absurd (SameCycle.refl _ _) away
        · exact absurd uPair.symm away
        · exact (hubPair.trans hubN).symm
        · exact hubN.symm
    have repStep : ∀ x y, S.Step x y → K.map.Connected (rep x) (rep y) := by
      intro x y st
      rcases st with st | st
      · change S.left x = y at st
        have xy : S.left.SameCycle x y := st ▸ TwoDartCycle.sameCycle_next
        by_cases away : S.left.SameCycle x d
        · have hx : ¬(x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)) := fun h =>
            (atU x away).elim h.1 h.2.1
          have hy : ¬(y ≠ d ∧ y ≠ S.left d ∧ y ≠ S.right d ∧ y ≠ S.right (S.left d)) := fun h =>
            (atU y (xy.symm.trans away)).elim h.1 h.2.1
          rw [repRemoved x hx, repRemoved y hy]
          exact Relation.EqvGen.refl _
        · apply K.map.connected_of_left_sameCycle
          apply vertex
          exact (repVertex x away).trans (xy.trans (repVertex y fun h => away (xy.trans h)).symm)
      · change S.right x = y at st
        by_cases hx : x ≠ d ∧ x ≠ S.left d ∧ x ≠ S.right d ∧ x ≠ S.right (S.left d)
        · have hy := mateKeep x hx
          rw [st] at hy
          refine Relation.EqvGen.rel _ _ (Or.inr ?_)
          change K.map.right (rep x) = rep y
          apply K.flag.injective
          rw [K.mate, repKeep x hx, repKeep y hy, st]
        · have hy : ¬(y ≠ d ∧ y ≠ S.left d ∧ y ≠ S.right d ∧ y ≠ S.right (S.left d)) := by
            intro hy
            have back' := mateKeep y hy
            rw [← st, C.pairInvolutive] at back'
            exact hx back'
          rw [repRemoved x hx, repRemoved y hy]
          exact Relation.EqvGen.refl _
    refine K.data_of data vertex outerSame (K.outerReach_of_rep data rep self repStep ?_) ?_
      (move.cut_plane C data.plane)
    · intro o ho
      by_cases keep : o ≠ d ∧ o ≠ S.left d ∧ o ≠ S.right d ∧ o ≠ S.right (S.left d)
      · refine ⟨move.survivor C o keep, ?_, ?_⟩ <;> rw [move.flag_survivor C]
        · exact Relation.EqvGen.refl _
        · exact ho
      · rcases removed o keep with rfl | rfl | rfl | rfl
        · exact absurd ho move.2.2.2
        · exact ⟨anchor, flagAnchor ▸ outerN _ (Or.inr rfl) ho⟩
        · exact ⟨anchor, flagAnchor ▸ outerN _ (Or.inl rfl) ho⟩
        · exact absurd ho petalBounded
    · intro e hm
      obtain ⟨g, same, hg⟩ := data.markedOuter (K.flag e) hm
      by_cases keep : g ≠ d ∧ g ≠ S.left d ∧ g ≠ S.right d ∧ g ≠ S.right (S.left d)
      · exact markGood e g same hg keep
      · rcases removed g keep with rfl | rfl | rfl | rfl
        · exact absurd same (notU e)
        · exact absurd (same.trans uPair.symm) (notU e)
        · refine ⟨anchor, vertex _ _ ?_, anchor, SameCycle.refl _ _, ?_⟩ <;> rw [flagAnchor]
          · exact same.trans (hubPair.trans hubN)
          · exact (outerN _ (Or.inl rfl) hg).2
        · exact absurd hg petalBounded

/-- The marks after LP are the old ones. -/
theorem cut_markedOf_iff (data : OpenSelectorData S C outer marked) (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔ marked ((move.cut C).flag e) := by
  constructor
  · rintro ⟨f, same, hf⟩
    exact (iff_of_sameCycle_of_invariant data.markedVertex ((move.cut_vertex_iff C e f).mp same)).mp hf
  · exact fun h => ⟨e, SameCycle.refl _ _, h⟩

end LeafAt

end SymPlGH.Decision.Even.Open
