module

public import SymPlGH.Decision.Even.Open.Cut
public import SymPlGH.Source.Permutation.PermutationEdgePairContraction
public import SymPlGH.Source.Permutation.PermutationEraseFirstReturn
public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbeddingComposition
public import SymPlGH.Source.Permutation.PermutationUnaryEdgePruning

/-!
# The cut of BO

Lemma 14.9, in the case where the exterior connects two boundary points to each other, and Theorem 42.1:
at a black face `B = {d, facePerm S d}` of length two whose two opposite faces
are the outer face `O`, the two edges of `B` are deleted. They form a two-edge cut, and the component falls into two,
each with a part of `O` as its outer face.

The map after the move is built in the face dual, where `B` is a vertex of degree two whose two edges end at the
vertex `O`: split this parallel petal (`splitParallelPetal` in the face dual: `B` becomes two unary vertices and `O`
splits at its two corners), then erase the two pendant edges (`OuterBigonAt.dualAfter`); the map after BO is its face
dual (`OuterBigonAt.cut`), plane because the split and the erasures keep the plane measure (`cut_plane`). With
`a = S.right d`, `e = facePerm S d`, `b = S.right e`, the split sends `a` to `S.left e` and `b` to `S.left d`, and the
rotation after the move is the first return of the old one (`OuterBigonAt.cut_left_firstReturn`); vertices are
unchanged, and two surviving darts lie on one face exactly when they did and lie on the same side of the bigon
(`cut_face_iff`, with `BigonSide`). The components after the move are the sides (`connected_of_split_connected`,
`split_connected_of_connected`): the outer face of each side is the part of `O` on it, the hypotheses of the open
selector hold after the move (`cut_data`), and by the clause of BO each side keeps a marked dart
(`cut_side_marked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

/-- A first return is determined by any return whose intermediate points avoid the embedding. -/
theorem firstReturn_eq_of_hit {α β : Type*} {p : Perm α} {r : Perm β} {emb : β → α}
    (inj : Function.Injective emb) (h : FirstReturnOnEmbedding p r emb) {w w' : β} {m : ℕ} (pos : 0 < m)
    (hit : (p ^ m) (emb w) = emb w') (miss : ∀ j, 0 < j → j < m → ∀ o, (p ^ j) (emb w) ≠ emb o) :
    r w = w' := by
  obtain ⟨k, kpos, ret, avoid⟩ := h w
  rcases lt_trichotomy k m with lt | rfl | gt
  · exact absurd ret (miss k kpos lt _)
  · exact inj (ret.symm.trans hit)
  · exact absurd hit (avoid m pos gt _)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} {outer marked : D → Prop} {d : D}

namespace OuterBigonAt

omit [Fintype D] [DecidableEq D] in
/-- The two darts of a face of length two and their mates are four different darts. -/
theorem bigon_distinct [Finite D] (C : S.CheckerboardColouring) (two : TwoDartCycle (facePerm S) d) :
    S.right d ≠ d ∧ S.right (facePerm S d) ≠ S.right d ∧ S.right (facePerm S d) ≠ d ∧
      facePerm S d ≠ S.right d ∧ facePerm S d ≠ d ∧ S.right (facePerm S d) ≠ facePerm S d := by
  have moved : S.left (S.right d) ≠ S.right d :=
    not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex (S.right d)
  refine ⟨C.pair_fixed_point_free d, fun h => two.distinct (S.right.injective h).symm, fun h => moved ?_, moved,
    two.distinct.symm, C.pair_fixed_point_free _⟩
  change facePerm S d = S.right d
  have mate := congrArg S.right h
  rwa [C.pairInvolutive] at mate

variable (C : S.CheckerboardColouring) (move : OuterBigonAt S C outer marked d)

/-- The face-dual split at the bigon, with the first pendant edge `{S.right d, d}` erased. -/
def firstErased : PermutationSystem (PairSurvivor (S.right d) d) :=
  (S.faceDual.splitParallelPetal d).erasePairedEdge (S.right d) d (bigon_distinct C move.1).1

/-- The second pendant edge after the first erasure: its end on the opposite face. -/
def secondEnd : PairSurvivor (S.right d) d :=
  ⟨S.right (facePerm S d), (bigon_distinct C move.1).2.1, (bigon_distinct C move.1).2.2.1⟩

/-- The second pendant edge after the first erasure: its unary end on the bigon. -/
def secondTip : PairSurvivor (S.right d) d :=
  ⟨facePerm S d, (bigon_distinct C move.1).2.2.2.1, (bigon_distinct C move.1).2.2.2.2.1⟩

/-- The second end of the cut is not its second tip. -/
theorem secondEnd_ne_tip : move.secondEnd C ≠ move.secondTip C :=
  fun h => (bigon_distinct C move.1).2.2.2.2.2 (congrArg Subtype.val h)

/-- The face dual of the map after BO: the split at the bigon with both pendant edges erased. -/
def dualAfter : PermutationSystem (PairSurvivor (move.secondEnd C) (move.secondTip C)) :=
  (move.firstErased C).erasePairedEdge (move.secondEnd C) (move.secondTip C) (move.secondEnd_ne_tip C)

/-- The original address of a dart after BO. -/
def origin : PairSurvivor (move.secondEnd C) (move.secondTip C) ↪ D :=
  ⟨fun z => z.val.val, Subtype.val_injective.comp Subtype.val_injective⟩

/-- A dart after BO is none of the four removed darts. -/
theorem origin_keep (z : PairSurvivor (move.secondEnd C) (move.secondTip C)) :
    move.origin C z ≠ S.right d ∧ move.origin C z ≠ d ∧ move.origin C z ≠ S.right (facePerm S d) ∧
      move.origin C z ≠ facePerm S d :=
  ⟨z.val.prop.1, z.val.prop.2, fun h => z.prop.1 (Subtype.ext h), fun h => z.prop.2 (Subtype.ext h)⟩

/-- The dart after BO at an original address that is not removed. -/
def survivor (x : D) (keep : x ≠ S.right d ∧ x ≠ d ∧ x ≠ S.right (facePerm S d) ∧ x ≠ facePerm S d) :
    PairSurvivor (move.secondEnd C) (move.secondTip C) :=
  ⟨⟨x, keep.1, keep.2.1⟩, fun h => keep.2.2.1 (congrArg Subtype.val h),
    fun h => keep.2.2.2 (congrArg Subtype.val h)⟩

/-- Every surviving dart comes from itself. -/
@[simp] theorem origin_survivor (x : D)
    (keep : x ≠ S.right d ∧ x ≠ d ∧ x ≠ S.right (facePerm S d) ∧ x ≠ facePerm S d) :
    move.origin C (move.survivor C x keep) = x := rfl

/-- The pairing after BO is the old pairing. -/
theorem origin_right (z : PairSurvivor (move.secondEnd C) (move.secondTip C)) :
    move.origin C ((move.dualAfter C).right z) = S.right (move.origin C z) := by
  have first := erasePair_paired_apply_val (S.faceDual.splitParallelPetal d).right (S.right d) d
    (bigon_distinct C move.1).1 (C.pairInvolutive d) C.pairInvolutive z.val
  have firstInvolutive : Function.Involutive (move.firstErased C).right :=
    erasePair_paired_involutive _ _ _ _ (C.pairInvolutive d) C.pairInvolutive
  have firstPair : (move.firstErased C).right (move.secondEnd C) = move.secondTip C := by
    apply Subtype.ext
    exact (erasePair_paired_apply_val _ _ _ _ (C.pairInvolutive d) C.pairInvolutive _).trans
      (C.pairInvolutive (facePerm S d))
  have second := erasePair_paired_apply_val (move.firstErased C).right (move.secondEnd C) (move.secondTip C)
    (move.secondEnd_ne_tip C) firstPair firstInvolutive z
  change ((move.dualAfter C).right z).val.val = S.right z.val.val
  rw [show ((move.dualAfter C).right z).val = (move.firstErased C).right z.val from second]
  exact first

/-- The right map of the dual state after the cut is an involution. -/
theorem right_involutive : Function.Involutive (move.dualAfter C).right := fun z =>
  (move.origin C).injective (by rw [move.origin_right, move.origin_right, C.pairInvolutive])

/-- The rotation of the face dual after BO is the first return of the split rotation. -/
theorem dual_left_firstReturn :
    FirstReturnOnEmbedding (S.faceDual.splitParallelPetal d).left (move.dualAfter C).left (move.origin C) :=
  FirstReturnOnEmbedding.trans _ _ _ Subtype.val Subtype.val Subtype.val_injective
    (erasePair_firstReturn _ _ _ _) (erasePair_firstReturn _ _ _ _)

/-- **The map after BO**: the face dual of `dualAfter`. -/
abbrev after : PermutationSystem (PairSurvivor (move.secondEnd C) (move.secondTip C)) :=
  (move.dualAfter C).faceDual

omit [Fintype D] in
include C in
/-- The split sends the end of the first edge on the opposite face to the successor of the second dart of the
bigon, and the end of the second edge to the successor of `d`. -/
theorem split_left_ends :
    (S.faceDual.splitParallelPetal d).left (S.right d) = S.left (facePerm S d) ∧
      (S.faceDual.splitParallelPetal d).left (S.right (facePerm S d)) = S.left d := by
  have ends := splitParallelPetal_mate (S := S.faceDual) C.faceDual d
  change (S.faceDual.splitParallelPetal d).left (S.right d) = S.left (S.right (S.right (facePerm S d))) ∧
    (S.faceDual.splitParallelPetal d).left (S.right (facePerm S d)) = S.left (S.right (S.right d)) at ends
  rwa [C.pairInvolutive, C.pairInvolutive] at ends

omit [Fintype D] in
include C move in
/-- Away from the four removed darts the split rotation is the face permutation. -/
theorem split_left_other (z : D)
    (keep : z ≠ S.right d ∧ z ≠ d ∧ z ≠ S.right (facePerm S d) ∧ z ≠ facePerm S d) :
    (S.faceDual.splitParallelPetal d).left z = facePerm S z :=
  splitParallelPetal_rotation_other (S := S.faceDual) d move.1 z keep.2.1 keep.2.2.2 keep.1 keep.2.2.1

include C move in
/-- The rotation at the two ends of the bigon: `S.left (S.right d) = facePerm S d` and
`S.left (S.right (facePerm S d)) = d`, and the successors of `d` and of `facePerm S d` are not removed when the
vertex keeps a third dart. -/
theorem left_ends :
    S.left (S.right d) = facePerm S d ∧ S.left (S.right (facePerm S d)) = d ∧
      S.left d ≠ S.right d ∧ S.left d ≠ d ∧ S.left d ≠ facePerm S d ∧
      S.left (facePerm S d) ≠ S.right (facePerm S d) ∧ S.left (facePerm S d) ≠ facePerm S d ∧
      S.left (facePerm S d) ≠ d := by
  have atD : S.left.SameCycle d (S.left d) := TwoDartCycle.sameCycle_next
  have atE : S.left.SameCycle (facePerm S d) (S.left (facePerm S d)) := TwoDartCycle.sameCycle_next
  have endE : S.left.SameCycle (S.right d) (facePerm S d) := TwoDartCycle.sameCycle_next
  refine ⟨rfl, move.1.second_to_first, fun h => C.mate_at_differentVertex d (h ▸ atD),
    not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex d, fun h => ?_, fun h => ?_,
    not_fixed_of_colour_flip C.faceColour C.colour_at_next_vertex _, fun h => ?_⟩
  · apply C.mate_at_differentVertex d
    have reach := atD
    rw [h] at reach
    exact reach.trans endE.symm
  · apply C.mate_at_differentVertex (facePerm S d)
    exact h ▸ atE
  · apply C.mate_at_differentVertex d
    have reach := endE.trans atE
    rw [h] at reach
    exact reach.symm

/-- **The rotation after BO** is the first return of the old rotation: the first surviving dart after the old
successor. -/
theorem after_left_firstReturn : FirstReturnOnEmbedding S.left (move.after C).left (move.origin C) := by
  intro z
  have keep := move.origin_keep C z
  have dualReturn := move.dual_left_firstReturn C
  have ends := split_left_ends (d := d) C
  have rot := left_ends C move
  let w := (move.dualAfter C).right z
  have hw : move.origin C w = S.right (move.origin C z) := move.origin_right C z
  have wKeep := move.origin_keep C w
  rw [hw] at wKeep
  have stepW : (S.faceDual.splitParallelPetal d).left (S.right (move.origin C z)) =
      S.left (move.origin C z) := by
    rw [split_left_other C move _ wKeep]
    change S.left (S.right (S.right (move.origin C z))) = _
    rw [C.pairInvolutive]
  have afterLeft : (move.after C).left z = (move.dualAfter C).left w := rfl
  have pow2 : ∀ (p : Perm D) (x : D), (p ^ 2) x = p (p x) := fun p x => by
    rw [pow_succ, Perm.mul_apply, pow_one]
  have pow3 : ∀ (p : Perm D) (x : D), (p ^ 3) x = p (p (p x)) := fun p x => by
    rw [pow_succ, Perm.mul_apply, pow2]
  have avoid : ∀ (x : D), (x = S.right d ∨ x = d ∨ x = S.right (facePerm S d) ∨ x = facePerm S d) →
      ∀ o, x ≠ move.origin C o := by
    intro x hx o h
    have ko := move.origin_keep C o
    rcases hx with rfl | rfl | rfl | rfl
    · exact ko.1 h.symm
    · exact ko.2.1 h.symm
    · exact ko.2.2.1 h.symm
    · exact ko.2.2.2 h.symm
  by_cases vKeep : S.left (move.origin C z) ≠ S.right d ∧ S.left (move.origin C z) ≠ d ∧
      S.left (move.origin C z) ≠ S.right (facePerm S d) ∧ S.left (move.origin C z) ≠ facePerm S d
  · have ret : (move.dualAfter C).left w = move.survivor C (S.left (move.origin C z)) vKeep :=
      firstReturn_eq_of_hit (move.origin C).injective dualReturn one_pos
        (by rw [pow_one, hw, stepW, origin_survivor]) (fun j h₁ h₂ => absurd h₂ (by omega))
    refine ⟨1, one_pos, ?_, fun j h₁ h₂ => absurd h₂ (by omega)⟩
    rw [pow_one, afterLeft, ret, origin_survivor]
  · have removed : S.left (move.origin C z) = S.right d ∨ S.left (move.origin C z) = d ∨
        S.left (move.origin C z) = S.right (facePerm S d) ∨ S.left (move.origin C z) = facePerm S d := by
      by_contra none
      simp only [not_or] at none
      exact vKeep none
    rcases removed with hv | hv | hv | hv
    · -- the old successor is the first mate: the next survivor is `S.left (facePerm S d)`
      have yKeep : S.left (facePerm S d) ≠ S.right d ∧ S.left (facePerm S d) ≠ d ∧
          S.left (facePerm S d) ≠ S.right (facePerm S d) ∧ S.left (facePerm S d) ≠ facePerm S d := by
        refine ⟨fun h => keep.2.2.2 (S.left.injective (hv.trans h.symm)), rot.2.2.2.2.2.2.2,
          rot.2.2.2.2.2.1, rot.2.2.2.2.2.2.1⟩
      have ret : (move.dualAfter C).left w = move.survivor C (S.left (facePerm S d)) yKeep := by
        refine firstReturn_eq_of_hit (move.origin C).injective dualReturn (by norm_num : 0 < 2) ?_ ?_
        · rw [pow2, hw, stepW, hv, ends.1, origin_survivor]
        · intro j h₁ h₂ o
          have hj : j = 1 := by omega
          rw [hj, pow_one, hw, stepW, hv]
          exact avoid _ (Or.inl rfl) o
      refine ⟨3, by norm_num, ?_, ?_⟩
      · rw [pow3, afterLeft, ret, origin_survivor, hv, rot.1]
      · intro j h₁ h₂ o
        rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · rw [pow_one, hv]
          exact avoid _ (Or.inl rfl) o
        · rw [pow2, hv, rot.1]
          exact avoid _ (Or.inr (Or.inr (Or.inr rfl))) o
    · exact absurd (S.left.injective (hv.trans rot.2.1.symm)) keep.2.2.1
    · -- the old successor is the second mate: the next survivor is `S.left d`
      have xKeep : S.left d ≠ S.right d ∧ S.left d ≠ d ∧ S.left d ≠ S.right (facePerm S d) ∧
          S.left d ≠ facePerm S d := by
        refine ⟨rot.2.2.1, rot.2.2.2.1, fun h => keep.2.1 (S.left.injective (hv.trans h.symm)),
          rot.2.2.2.2.1⟩
      have ret : (move.dualAfter C).left w = move.survivor C (S.left d) xKeep := by
        refine firstReturn_eq_of_hit (move.origin C).injective dualReturn (by norm_num : 0 < 2) ?_ ?_
        · rw [pow2, hw, stepW, hv, ends.2, origin_survivor]
        · intro j h₁ h₂ o
          have hj : j = 1 := by omega
          rw [hj, pow_one, hw, stepW, hv]
          exact avoid _ (Or.inr (Or.inr (Or.inl rfl))) o
      refine ⟨3, by norm_num, ?_, ?_⟩
      · rw [pow3, afterLeft, ret, origin_survivor, hv, rot.2.1]
      · intro j h₁ h₂ o
        rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · rw [pow_one, hv]
          exact avoid _ (Or.inr (Or.inr (Or.inl rfl))) o
        · rw [pow2, hv, rot.2.1]
          exact avoid _ (Or.inr (Or.inl rfl)) o
    · exact absurd (S.left.injective (hv.trans rot.1.symm)) keep.1

omit [Fintype D] in
include C in
/-- The split rotation keeps the face colour: the two darts of the bigon have one colour, and so do the two ends of
its edges on the opposite side. -/
theorem split_faceColour (z : D) :
    C.faceColour ((S.faceDual.splitParallelPetal d).left z) = C.faceColour z := by
  have swapColour : ∀ u v w : D, C.faceColour u = C.faceColour v →
      C.faceColour (Equiv.swap u v w) = C.faceColour w := by
    intro u v w same
    by_cases hu : w = u
    · rw [hu, Equiv.swap_apply_left, same]
    · by_cases hv : w = v
      · rw [hv, Equiv.swap_apply_right, same]
      · rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  change C.faceColour (Equiv.swap (facePerm S (S.right d)) (facePerm S (S.right (facePerm S d)))
    (Equiv.swap d (facePerm S d) (facePerm S z))) = _
  rw [swapColour, swapColour, C.colourAtFace]
  · exact (C.colourAtFace d).symm
  · rw [C.colourAtFace, C.colourAtFace, C.colourAcrossEdge, C.colourAcrossEdge, C.colourAtFace]

/-- The checkerboard colouring after BO, read at the original darts. -/
def afterColouring : (move.after C).CheckerboardColouring where
  shore z := C.shore (move.origin C z)
  faceColour z := C.faceColour (move.origin C z)
  pairInvolutive := move.right_involutive C
  shoreAtVertex z := by
    obtain ⟨k, -, hk, -⟩ := move.after_left_firstReturn C z
    exact C.sameShore_of_sameVertex ⟨k, by rw [zpow_natCast]; exact hk⟩
  shoreAcrossEdge z := by
    change C.shore (move.origin C ((move.dualAfter C).right z)) = _
    rw [move.origin_right, C.shoreAcrossEdge]
  colourAtFace z := by
    have face : (move.after C).left * (move.after C).right = (move.dualAfter C).left :=
      (move.dualAfter C).faceDual_face (move.right_involutive C)
    change C.faceColour (move.origin C (((move.after C).left * (move.after C).right) z)) = _
    rw [face]
    obtain ⟨m, -, hm, -⟩ := move.dual_left_firstReturn C z
    rw [← hm]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, split_faceColour C, ih]
  colourAcrossEdge z := by
    change C.faceColour (move.origin C ((move.dualAfter C).right z)) = _
    rw [move.origin_right, C.colourAcrossEdge]

/-- **The map after BO** on the surviving darts. -/
def cut : OpenCut S C where
  Dart := PairSurvivor (move.secondEnd C) (move.secondTip C)
  map := move.after C
  colouring := move.afterColouring C
  flag := move.origin C
  mate := move.origin_right C
  shore _ := rfl
  faceColour _ := rfl
  card := by
    have first := card_pairSurvivor_add_two (S.right d) d (bigon_distinct C move.1).1
    have second := card_pairSurvivor_add_two (move.secondEnd C) (move.secondTip C) (move.secondEnd_ne_tip C)
    omega

/-- The surviving darts after BO are the darts other than the two darts of the bigon and their mates. -/
theorem cut_flag_iff (x : D) :
    (∃ e, (move.cut C).flag e = x) ↔
      x ≠ S.right d ∧ x ≠ d ∧ x ≠ S.right (facePerm S d) ∧ x ≠ facePerm S d :=
  ⟨fun ⟨e, he⟩ => he ▸ move.origin_keep C e, fun keep => ⟨move.survivor C x keep, rfl⟩⟩

/-- The rotation after BO is the first return of the old one. -/
theorem cut_left_firstReturn : FirstReturnOnEmbedding S.left (move.cut C).map.left (move.cut C).flag :=
  move.after_left_firstReturn C

/-- The vertices after BO are the old ones. -/
theorem cut_vertex_iff (e f : (move.cut C).Dart) :
    (move.cut C).map.left.SameCycle e f ↔ S.left.SameCycle ((move.cut C).flag e) ((move.cut C).flag f) :=
  (FirstReturnOnEmbedding.sameCycle_iff S.left _ _ (move.origin C).injective
    (move.after_left_firstReturn C) e f).symm

/-- The face permutation after BO is the first return of the split rotation. -/
theorem cut_face_firstReturn :
    FirstReturnOnEmbedding (S.faceDual.splitParallelPetal d).left (facePerm (move.cut C).map)
      (move.cut C).flag := by
  have face : (move.after C).left * (move.after C).right = (move.dualAfter C).left :=
    (move.dualAfter C).faceDual_face (move.right_involutive C)
  change FirstReturnOnEmbedding _ ((move.after C).left * (move.after C).right) _
  rw [face]
  exact move.dual_left_firstReturn C

omit [Fintype D] in
/-- Erasing a paired edge with a unary end keeps the plane measure. -/
theorem erasePendant_planarEulerMeasure {α : Type*} [Fintype α] [DecidableEq α] (H : PermutationSystem α)
    (a t : α) (ne : a ≠ t) (pair : H.right a = t) (inv : Function.Involutive H.right) (unary : H.left t = t) :
    (H.erasePairedEdge a t ne).planarEulerMeasure = H.planarEulerMeasure := by
  have different : ¬ H.left.SameCycle a t := fun same => ne (sameCycle_eq_of_fixed same.symm unary)
  have size := card_pairSurvivor_add_two a t ne
  have edges : Fintype.card (PairSurvivor a t) / 2 + 1 = Fintype.card α / 2 := by omega
  rw [← H.contractNonloopEdge_eq_erasePairedEdge_of_second_fixed a t ne unary]
  exact H.contractNonloopEdge_eulerMeasure a t ne pair inv different _ _ edges

/-- **The map after BO is plane**, given that the two opposite faces are one face. -/
theorem cut_plane (plane : S.planarEulerMeasure = 0)
    (parallel : (facePerm S).SameCycle (S.right d) (S.right (facePerm S d))) :
    (move.cut C).map.planarEulerMeasure = 0 := by
  have inv := C.pairInvolutive
  have planeDual : S.faceDual.planarEulerMeasure = 0 := (S.faceDual_planarEulerMeasure inv).trans plane
  have twoDual : TwoDartCycle S.faceDual.left d := move.1
  have split := S.faceDual.splitParallelPetal_plane_components C.faceDual planeDual d twoDual parallel
  have ends := splitParallelPetal_end (S := S.faceDual) C.faceDual d twoDual
  have firstStep := erasePendant_planarEulerMeasure (S.faceDual.splitParallelPetal d) (S.right d) d
    (bigon_distinct C move.1).1 (inv d) inv ends.1
  have firstInvolutive : Function.Involutive (move.firstErased C).right :=
    erasePair_paired_involutive _ _ _ _ (inv d) inv
  have firstPair : (move.firstErased C).right (move.secondEnd C) = move.secondTip C := by
    apply Subtype.ext
    exact (erasePair_paired_apply_val _ _ _ _ (inv d) inv _).trans (inv (facePerm S d))
  have tipFixed : (move.firstErased C).left (move.secondTip C) = move.secondTip C := by
    apply Subtype.ext
    have read := erasePair_apply_val_of_second_fixed (S.faceDual.splitParallelPetal d).left (S.right d) d
      (bigon_distinct C move.1).1 ends.1 (move.secondTip C)
    change ((move.firstErased C).left (move.secondTip C)).val = _ at read
    rw [read]
    change (if (S.faceDual.splitParallelPetal d).left (facePerm S d) = S.right d then _ else
      (S.faceDual.splitParallelPetal d).left (facePerm S d)) = facePerm S d
    have fixedE : (S.faceDual.splitParallelPetal d).left (facePerm S d) = facePerm S d := ends.2
    rw [fixedE, ite_eq_right (bigon_distinct C move.1).2.2.2.1]
  have secondStep := erasePendant_planarEulerMeasure (move.firstErased C) (move.secondEnd C) (move.secondTip C)
    (move.secondEnd_ne_tip C) firstPair firstInvolutive tipFixed
  change (move.dualAfter C).faceDual.planarEulerMeasure = 0
  rw [(move.dualAfter C).faceDual_planarEulerMeasure (move.right_involutive C)]
  change ((move.firstErased C).erasePairedEdge _ _ _).planarEulerMeasure = 0
  rw [secondStep]
  change ((S.faceDual.splitParallelPetal d).erasePairedEdge _ _ _).planarEulerMeasure = 0
  rw [firstStep]
  exact split.1

/-! ### The two sides after BO -/

include move in
/-- The two opposite faces of the outer bigon are the outer face, one face. -/
theorem parallel (data : OpenSelectorData S C outer marked) :
    (facePerm S).SameCycle (S.right d) (S.right (facePerm S d)) := by
  refine data.outerUnique _ _ move.2.2.1 move.2.2.2.1 ?_
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr (C.pairInvolutive d))) ?_
  exact Relation.EqvGen.trans _ _ _ (S.connected_of_mul_sameCycle TwoDartCycle.sameCycle_next)
    (Relation.EqvGen.rel _ _ (Or.inr rfl))

include move in
/-- The two sides of the outer bigon are separated in the split. -/
theorem split_separate (data : OpenSelectorData S C outer marked) :
    ¬ (S.faceDual.splitParallelPetal d).Connected (S.right d) (S.right (facePerm S d)) :=
  (S.faceDual.splitParallelPetal_plane_components C.faceDual
    ((S.faceDual_planarEulerMeasure C.pairInvolutive).trans data.plane) d move.1 (move.parallel C data)).2.2

include move in
/-- The split refines the components of the map. -/
theorem connected_of_split (data : OpenSelectorData S C outer marked) {u v : D}
    (link : (S.faceDual.splitParallelPetal d).Connected u v) : S.Connected u v := by
  induction link with
  | rel z w st =>
    rcases st with st | st
    · change (S.faceDual.splitParallelPetal d).left z = w at st
      have step : (S.faceDual.splitParallelPetal d).left.SameCycle z w := by
        rw [← st]
        exact TwoDartCycle.sameCycle_next
      exact S.connected_of_mul_sameCycle
        (splitParallelPetal_sameVertex (S := S.faceDual) C.faceDual d move.1 (move.parallel C data) step)
    · change S.right z = w at st
      exact Relation.EqvGen.rel _ _ (Or.inr st)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-- A component path after BO is a component path of the split. -/
theorem split_connected_of_connected {u v : PairSurvivor (move.secondEnd C) (move.secondTip C)}
    (link : (move.after C).Connected u v) :
    (S.faceDual.splitParallelPetal d).Connected (move.origin C u) (move.origin C v) := by
  induction link with
  | rel z w st =>
    rcases st with st | st
    · change (move.after C).left z = w at st
      subst st
      obtain ⟨m, -, hm, -⟩ := move.dual_left_firstReturn C ((move.dualAfter C).right z)
      have along : (S.faceDual.splitParallelPetal d).Connected (move.origin C ((move.dualAfter C).right z))
          (move.origin C ((move.dualAfter C).left ((move.dualAfter C).right z))) :=
        (S.faceDual.splitParallelPetal d).connected_of_left_sameCycle ⟨m, by rw [zpow_natCast]; exact hm⟩
      rw [move.origin_right] at along
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)) along
    · change (move.after C).right z = w at st
      subst st
      exact Relation.EqvGen.rel _ _ (Or.inr (move.origin_right C z).symm)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

omit [Fintype D] in
include C in
/-- The face permutation of the split is the old rotation conjugated by the exchange of the two darts of the
bigon. -/
theorem split_face_apply (z : D) :
    ((S.faceDual.splitParallelPetal d).left * (S.faceDual.splitParallelPetal d).right)
        (Equiv.swap d (facePerm S d) z) = Equiv.swap d (facePerm S d) (S.left z) := by
  have face := splitParallelPetal_face_eq (S := S.faceDual) C.faceDual d
  rw [face, S.faceDual_face C.pairInvolutive]
  change Equiv.swap d (facePerm S d) (S.left (Equiv.swap d (facePerm S d) (Equiv.swap d (facePerm S d) z))) = _
  rw [Equiv.swap_apply_self]

include C move in
/-- **The sides of the outer bigon**: after exchanging the two darts of the bigon, every dart of the old component
lies on the side of `S.right d` or on the side of `S.right (facePerm S d)`. -/
theorem side_of_connected {z : D} (link : S.Connected z d) :
    (S.faceDual.splitParallelPetal d).Connected (S.right d) (Equiv.swap d (facePerm S d) z) ∨
      (S.faceDual.splitParallelPetal d).Connected (S.right (facePerm S d)) (Equiv.swap d (facePerm S d) z) := by
  let split := S.faceDual.splitParallelPetal d
  let τ := Equiv.swap d (facePerm S d)
  let Q : D → Prop := fun z => split.Connected (S.right d) (τ z) ∨ split.Connected (S.right (facePerm S d)) (τ z)
  have inv := C.pairInvolutive
  have distinct := bigon_distinct C move.1
  have joinLeft : ∀ z, split.Connected (τ z) (τ (S.left z)) := fun z => by
    have read := split_face_apply (d := d) C z
    exact split.connected_of_mul_sameCycle (read ▸ TwoDartCycle.sameCycle_next)
  have invLeft : ∀ z, Q (S.left z) ↔ Q z := fun z => by
    have j := joinLeft z
    exact or_congr ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ j),
        fun h => Relation.EqvGen.trans _ _ _ h j⟩
      ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ j),
        fun h => Relation.EqvGen.trans _ _ _ h j⟩
  have aSide : split.Connected (S.right d) (S.right d) := Relation.EqvGen.refl _
  have dToA : split.Connected (S.right d) d := Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
  have eToB : split.Connected (S.right (facePerm S d)) (facePerm S d) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
  have special : ∀ z, (z = S.right d ∨ z = d ∨ z = S.right (facePerm S d) ∨ z = facePerm S d) → Q z := by
    intro z hz
    rcases hz with h | h | h | h <;> rw [h]
    · left
      rw [show τ (S.right d) = S.right d from Equiv.swap_apply_of_ne_of_ne distinct.1 distinct.2.2.2.1.symm]
      exact aSide
    · right
      rw [show τ d = facePerm S d from Equiv.swap_apply_left _ _]
      exact eToB
    · right
      rw [show τ (S.right (facePerm S d)) = S.right (facePerm S d) from
        Equiv.swap_apply_of_ne_of_ne distinct.2.2.1 distinct.2.2.2.2.2]
      exact Relation.EqvGen.refl _
    · left
      rw [show τ (facePerm S d) = d from Equiv.swap_apply_right _ _]
      exact dToA
  have invRight : ∀ z, Q (S.right z) ↔ Q z := fun z => by
    by_cases hz : z = S.right d ∨ z = d ∨ z = S.right (facePerm S d) ∨ z = facePerm S d
    · have hr : S.right z = S.right d ∨ S.right z = d ∨ S.right z = S.right (facePerm S d) ∨
          S.right z = facePerm S d := by
        rcases hz with h | h | h | h <;> rw [h]
        · exact Or.inr (Or.inl (inv d))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (inv _)))
        · exact Or.inr (Or.inr (Or.inl rfl))
      exact ⟨fun _ => special z hz, fun _ => special _ hr⟩
    · simp only [not_or] at hz
      have fixZ : τ z = z := Equiv.swap_apply_of_ne_of_ne hz.2.1 hz.2.2.2
      have fixR : τ (S.right z) = S.right z := Equiv.swap_apply_of_ne_of_ne
        (fun h => hz.1 (by rw [← h, inv])) (fun h => hz.2.2.1 (by rw [← h, inv]))
      have j : split.Connected z (S.right z) := Relation.EqvGen.rel _ _ (Or.inr rfl)
      change (split.Connected (S.right d) (τ (S.right z)) ∨ split.Connected (S.right (facePerm S d)) (τ (S.right z))) ↔
        (split.Connected (S.right d) (τ z) ∨ split.Connected (S.right (facePerm S d)) (τ z))
      rw [fixZ, fixR]
      exact or_congr ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ j),
        fun h => Relation.EqvGen.trans _ _ _ h j⟩
        ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ j),
        fun h => Relation.EqvGen.trans _ _ _ h j⟩
  exact (iff_of_connected_of_invariant invLeft invRight link).mpr (special d (Or.inr (Or.inl rfl)))

/-- The face permutation after BO, at a dart whose split successor survives, is that successor. -/
theorem face_of_keep (u : PairSurvivor (move.secondEnd C) (move.secondTip C))
    (keep : (S.faceDual.splitParallelPetal d).left (move.origin C u) ≠ S.right d ∧
      (S.faceDual.splitParallelPetal d).left (move.origin C u) ≠ d ∧
      (S.faceDual.splitParallelPetal d).left (move.origin C u) ≠ S.right (facePerm S d) ∧
      (S.faceDual.splitParallelPetal d).left (move.origin C u) ≠ facePerm S d) :
    ((move.after C).left * (move.after C).right) u =
      move.survivor C ((S.faceDual.splitParallelPetal d).left (move.origin C u)) keep := by
  rw [(move.dualAfter C).faceDual_face (move.right_involutive C)]
  exact firstReturn_eq_of_hit (move.origin C).injective (move.dual_left_firstReturn C) one_pos
    (by rw [pow_one]; rfl) (fun j h₁ h₂ => absurd h₂ (by omega))

/-- The face permutation after BO, at a dart whose split successor is an end `r` of the removed edges on the
opposite face, is the split successor of `r` when it survives. -/
theorem face_of_end (u : PairSurvivor (move.secondEnd C) (move.secondTip C)) {r : D}
    (hr : (S.faceDual.splitParallelPetal d).left (move.origin C u) = r)
    (removed : r = S.right d ∨ r = S.right (facePerm S d))
    (keep : (S.faceDual.splitParallelPetal d).left r ≠ S.right d ∧ (S.faceDual.splitParallelPetal d).left r ≠ d ∧
      (S.faceDual.splitParallelPetal d).left r ≠ S.right (facePerm S d) ∧
      (S.faceDual.splitParallelPetal d).left r ≠ facePerm S d) :
    ((move.after C).left * (move.after C).right) u =
      move.survivor C ((S.faceDual.splitParallelPetal d).left r) keep := by
  rw [(move.dualAfter C).faceDual_face (move.right_involutive C)]
  refine firstReturn_eq_of_hit (move.origin C).injective (move.dual_left_firstReturn C) (by norm_num : 0 < 2)
    (by rw [pow_succ, Perm.mul_apply, pow_one, hr]; rfl) ?_
  intro j h₁ h₂ o ho
  have hj : j = 1 := by omega
  rw [hj, pow_one, hr] at ho
  have ko := move.origin_keep C o
  rcases removed with rfl | rfl
  · exact ko.1 ho.symm
  · exact ko.2.2.1 ho.symm

include move in
omit [Fintype D] in
/-- The side of the first edge is the edge alone when the vertex of `facePerm S d` has degree two. -/
theorem side_small_first (two : S.left (facePerm S d) = S.right d) {w : D}
    (link : (S.faceDual.splitParallelPetal d).Connected (S.right d) w) : w = S.right d ∨ w = d := by
  let split := S.faceDual.splitParallelPetal d
  have ends := split_left_ends (d := d) C
  have fixed := splitParallelPetal_end (S := S.faceDual) C.faceDual d move.1
  have loop : split.left (S.right d) = S.right d := ends.1.trans two
  have invLeft : ∀ z, (split.left z = S.right d ∨ split.left z = d) ↔ (z = S.right d ∨ z = d) := by
    intro z
    constructor
    · rintro (h | h)
      · exact Or.inl (split.left.injective (h.trans loop.symm))
      · exact Or.inr (split.left.injective (h.trans fixed.1.symm))
    · rintro (h | h)
      · exact Or.inl (by rw [h]; exact loop)
      · exact Or.inr (by rw [h]; exact fixed.1)
  have invRight : ∀ z, (split.right z = S.right d ∨ split.right z = d) ↔ (z = S.right d ∨ z = d) := fun z => by
    have inv := C.pairInvolutive
    change (S.right z = S.right d ∨ S.right z = d) ↔ _
    constructor
    · rintro (h | h)
      · exact Or.inr (S.right.injective h)
      · exact Or.inl (by rw [← h, inv])
    · rintro (rfl | rfl)
      · exact Or.inr (inv _)
      · exact Or.inl rfl
  exact (iff_of_connected_of_invariant (S := split) (P := fun z => z = S.right d ∨ z = d) invLeft invRight
    link).mp (Or.inl rfl)

include move in
omit [Fintype D] in
/-- The side of the second edge is the edge alone when the vertex of `d` has degree two. -/
theorem side_small_second (two : S.left d = S.right (facePerm S d)) {w : D}
    (link : (S.faceDual.splitParallelPetal d).Connected (S.right (facePerm S d)) w) :
    w = S.right (facePerm S d) ∨ w = facePerm S d := by
  let split := S.faceDual.splitParallelPetal d
  have ends := split_left_ends (d := d) C
  have fixed := splitParallelPetal_end (S := S.faceDual) C.faceDual d move.1
  have loop : split.left (S.right (facePerm S d)) = S.right (facePerm S d) := ends.2.trans two
  have fixedE : split.left (facePerm S d) = facePerm S d := fixed.2
  have invLeft : ∀ z, (split.left z = S.right (facePerm S d) ∨ split.left z = facePerm S d) ↔
      (z = S.right (facePerm S d) ∨ z = facePerm S d) := by
    intro z
    constructor
    · rintro (h | h)
      · exact Or.inl (split.left.injective (h.trans loop.symm))
      · exact Or.inr (split.left.injective (h.trans fixedE.symm))
    · rintro (h | h)
      · exact Or.inl (by rw [h]; exact loop)
      · exact Or.inr (by rw [h]; exact fixedE)
  have invRight : ∀ z, (split.right z = S.right (facePerm S d) ∨ split.right z = facePerm S d) ↔
      (z = S.right (facePerm S d) ∨ z = facePerm S d) := fun z => by
    have inv := C.pairInvolutive
    change (S.right z = S.right (facePerm S d) ∨ S.right z = facePerm S d) ↔ _
    constructor
    · rintro (h | h)
      · exact Or.inr (S.right.injective h)
      · exact Or.inl (by rw [← h, inv])
    · rintro (rfl | rfl)
      · exact Or.inr (inv _)
      · exact Or.inl rfl
  exact (iff_of_connected_of_invariant (S := split)
    (P := fun z => z = S.right (facePerm S d) ∨ z = facePerm S d) invLeft invRight link).mp (Or.inl rfl)

/-- **The components after BO are the sides**: two surviving darts joined in the split are joined after the move. -/
theorem connected_of_split_connected {u v : PairSurvivor (move.secondEnd C) (move.secondTip C)}
    (link : (S.faceDual.splitParallelPetal d).Connected (move.origin C u) (move.origin C v)) :
    (move.after C).Connected u v := by
  let split := S.faceDual.splitParallelPetal d
  let keepP : D → Prop := fun x => x ≠ S.right d ∧ x ≠ d ∧ x ≠ S.right (facePerm S d) ∧ x ≠ facePerm S d
  have ends := split_left_ends (d := d) C
  have fixed := splitParallelPetal_end (S := S.faceDual) C.faceDual d move.1
  have fixedE : split.left (facePerm S d) = facePerm S d := fixed.2
  have rot := left_ends C move
  have inv := C.pairInvolutive
  let repA : PairSurvivor (move.secondEnd C) (move.secondTip C) :=
    if h : keepP (S.left (facePerm S d)) then move.survivor C _ h else u
  let repB : PairSurvivor (move.secondEnd C) (move.secondTip C) :=
    if h : keepP (S.left d) then move.survivor C _ h else u
  let rep : D → PairSurvivor (move.secondEnd C) (move.secondTip C) := fun x =>
    if h : keepP x then move.survivor C x h else if x = S.right d ∨ x = d then repA else repB
  have repKeep : ∀ x (h : keepP x), rep x = move.survivor C x h := fun x h => by
    simp only [rep, dite_eq_left h]
  have repFirst : ∀ x, (x = S.right d ∨ x = d) → rep x = repA := fun x hx => by
    have notKeep : ¬ keepP x := fun h => hx.elim h.1 h.2.1
    simp only [rep, dite_eq_right notKeep, ite_eq_left hx]
  have repSecond : ∀ x, (x = S.right (facePerm S d) ∨ x = facePerm S d) → rep x = repB := fun x hx => by
    have notKeep : ¬ keepP x := fun h => hx.elim h.2.2.1 h.2.2.2
    have notFirst : ¬(x = S.right d ∨ x = d) := by
      rintro (h | h) <;> rcases hx with h' | h'
      · exact (bigon_distinct C move.1).2.1 (h'.symm.trans h)
      · exact (bigon_distinct C move.1).2.2.2.1 (h'.symm.trans h)
      · exact (bigon_distinct C move.1).2.2.1 (h'.symm.trans h)
      · exact (bigon_distinct C move.1).2.2.2.2.1 (h'.symm.trans h)
    simp only [rep, dite_eq_right notKeep, ite_eq_right notFirst]
  have repAKeep : ∀ h : keepP (S.left (facePerm S d)), repA = move.survivor C _ h := fun h => by
    simp only [repA, dite_eq_left h]
  have repBKeep : ∀ h : keepP (S.left d), repB = move.survivor C _ h := fun h => by
    simp only [repB, dite_eq_left h]
  have self : ∀ w, rep (move.origin C w) = w := fun w => by
    rw [repKeep _ (move.origin_keep C w)]
    rfl
  -- the ends of the removed edges on the opposite face
  have yOf : ¬ keepP (S.left (facePerm S d)) → S.left (facePerm S d) = S.right d := by
    intro h
    by_contra hy
    exact h ⟨hy, rot.2.2.2.2.2.2.2, rot.2.2.2.2.2.1, rot.2.2.2.2.2.2.1⟩
  have xOf : ¬ keepP (S.left d) → S.left d = S.right (facePerm S d) := by
    intro h
    by_contra hx
    exact h ⟨rot.2.2.1, rot.2.2.2.1, hx, rot.2.2.2.2.1⟩
  have faceStep : ∀ w : PairSurvivor (move.secondEnd C) (move.secondTip C),
      (move.after C).Connected w (((move.after C).left * (move.after C).right) w) := fun w =>
    (move.after C).connected_of_mul_sameCycle TwoDartCycle.sameCycle_next
  have repStep : ∀ x z, split.Step x z → (move.after C).Connected (rep x) (rep z) := by
    intro x z st
    rcases st with st | st
    · change split.left x = z at st
      by_cases hx : keepP x
      · by_cases hz : keepP z
        · rw [repKeep x hx, repKeep z hz]
          have keepZ : keepP (split.left (move.origin C (move.survivor C x hx))) := by
            change keepP (split.left x)
            rw [st]
            exact hz
          have read := move.face_of_keep C (move.survivor C x hx) keepZ
          have same : move.survivor C (split.left (move.origin C (move.survivor C x hx))) keepZ =
              move.survivor C z hz := (move.origin C).injective st
          rw [same] at read
          rw [← read]
          exact faceStep _
        · have removed : z = S.right d ∨ z = d ∨ z = S.right (facePerm S d) ∨ z = facePerm S d := by
            by_contra none
            simp only [not_or] at none
            exact hz none
          rcases removed with hz' | hz' | hz' | hz'
          · by_cases hy : keepP (S.left (facePerm S d))
            · rw [repKeep x hx, repFirst z (Or.inl hz'), repAKeep hy]
              have keepR : keepP (split.left (S.right d)) := by
                rw [ends.1]
                exact hy
              have read := move.face_of_end C (move.survivor C x hx) (r := S.right d)
                (by rw [origin_survivor, st, hz']) (Or.inl rfl) keepR
              have same : move.survivor C (split.left (S.right d)) keepR =
                  move.survivor C (S.left (facePerm S d)) hy := (move.origin C).injective ends.1
              rw [same] at read
              rw [← read]
              exact faceStep _
            · have loop := (ends.1.trans (yOf hy))
              exact absurd (split.left.injective (st.trans (hz'.trans loop.symm))) hx.1
          · exact absurd (split.left.injective (st.trans (hz'.trans fixed.1.symm))) hx.2.1
          · by_cases hxx : keepP (S.left d)
            · rw [repKeep x hx, repSecond z (Or.inl hz'), repBKeep hxx]
              have keepR : keepP (split.left (S.right (facePerm S d))) := by
                rw [ends.2]
                exact hxx
              have read := move.face_of_end C (move.survivor C x hx) (r := S.right (facePerm S d))
                (by rw [origin_survivor, st, hz']) (Or.inr rfl) keepR
              have same : move.survivor C (split.left (S.right (facePerm S d))) keepR =
                  move.survivor C (S.left d) hxx := (move.origin C).injective ends.2
              rw [same] at read
              rw [← read]
              exact faceStep _
            · have loop := (ends.2.trans (xOf hxx))
              exact absurd (split.left.injective (st.trans (hz'.trans loop.symm))) hx.2.2.1
          · exact absurd (split.left.injective (st.trans (hz'.trans fixedE.symm))) hx.2.2.2
      · have removed : x = S.right d ∨ x = d ∨ x = S.right (facePerm S d) ∨ x = facePerm S d := by
          by_contra none
          simp only [not_or] at none
          exact hx none
        rcases removed with hx' | hx' | hx' | hx'
        · -- the split successor of the first end is `S.left (facePerm S d)`
          rw [repFirst x (Or.inl hx')]
          rw [hx', ends.1] at st
          by_cases hy : keepP (S.left (facePerm S d))
          · rw [repAKeep hy, ← st, repKeep _ hy]
            exact Relation.EqvGen.refl _
          · rw [← st, yOf hy, repFirst _ (Or.inl rfl)]
            exact Relation.EqvGen.refl _
        · rw [hx', fixed.1] at st
          rw [repFirst x (Or.inr hx'), ← st, repFirst d (Or.inr rfl)]
          exact Relation.EqvGen.refl _
        · rw [repSecond x (Or.inl hx')]
          rw [hx', ends.2] at st
          by_cases hxx : keepP (S.left d)
          · rw [repBKeep hxx, ← st, repKeep _ hxx]
            exact Relation.EqvGen.refl _
          · rw [← st, xOf hxx, repSecond _ (Or.inl rfl)]
            exact Relation.EqvGen.refl _
        · rw [hx', fixedE] at st
          rw [repSecond x (Or.inr hx'), ← st, repSecond _ (Or.inr rfl)]
          exact Relation.EqvGen.refl _
    · change S.right x = z at st
      by_cases hx : keepP x
      · have hz : keepP z := by
          rw [← st]
          refine ⟨fun h => hx.2.1 (S.right.injective h), fun h => hx.1 ?_,
            fun h => hx.2.2.2 (S.right.injective h), fun h => hx.2.2.1 ?_⟩
          · rw [← h, inv]
          · rw [← h, inv]
        rw [repKeep x hx, repKeep z hz]
        refine Relation.EqvGen.rel _ _ (Or.inr ?_)
        change (move.after C).right (move.survivor C x hx) = move.survivor C z hz
        apply (move.origin C).injective
        change move.origin C ((move.dualAfter C).right (move.survivor C x hx)) = _
        rw [move.origin_right, origin_survivor, origin_survivor, st]
      · have removed : x = S.right d ∨ x = d ∨ x = S.right (facePerm S d) ∨ x = facePerm S d := by
          by_contra none
          simp only [not_or] at none
          exact hx none
        rcases removed with hx' | hx' | hx' | hx'
        · rw [repFirst x (Or.inl hx'), repFirst z (Or.inr (by rw [← st, hx', inv]))]
          exact Relation.EqvGen.refl _
        · rw [repFirst x (Or.inr hx'), repFirst z (Or.inl (by rw [← st, hx']))]
          exact Relation.EqvGen.refl _
        · rw [repSecond x (Or.inl hx'), repSecond z (Or.inr (by rw [← st, hx', inv]))]
          exact Relation.EqvGen.refl _
        · rw [repSecond x (Or.inr hx'), repSecond z (Or.inl (by rw [← st, hx']))]
          exact Relation.EqvGen.refl _
  have mapped : ∀ a b, split.Connected a b → (move.after C).Connected (rep a) (rep b) := by
    intro a b l
    induction l with
    | rel x z st => exact repStep x z st
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second
  have joined := mapped _ _ link
  rwa [self, self] at joined

/-- A surviving dart at the vertex of `d` sees the successor of `d`: it survives, is at the same vertex after the
move, and lies on the outer face. -/
theorem end_first (data : OpenSelectorData S C outer marked) (w : PairSurvivor (move.secondEnd C) (move.secondTip C))
    (atP : S.left.SameCycle (move.origin C w) d) :
    ∃ h : S.left d ≠ S.right d ∧ S.left d ≠ d ∧ S.left d ≠ S.right (facePerm S d) ∧ S.left d ≠ facePerm S d,
      (move.after C).left.SameCycle w (move.survivor C (S.left d) h) ∧ outer (S.left d) := by
  have rot := left_ends C move
  have keep := move.origin_keep C w
  have notB : S.left d ≠ S.right (facePerm S d) := by
    intro h
    have cyc : TwoDartCycle S.left d := ⟨rot.2.2.2.1.symm, rfl, by rw [h]; exact rot.2.1⟩
    rcases (TwoDartCycle.sameCycle_iff cyc).mp atP.symm with h' | h'
    · exact keep.2.1 h'
    · exact keep.2.2.1 (h'.trans h)
  refine ⟨⟨rot.2.2.1, rot.2.2.2.1, notB, rot.2.2.2.2.1⟩, ?_, ?_⟩
  · apply ((FirstReturnOnEmbedding.sameCycle_iff S.left _ _ (move.origin C).injective
      (move.after_left_firstReturn C) _ _).mp)
    exact atP.trans TwoDartCycle.sameCycle_next
  · have onFace : (facePerm S) (S.right d) = S.left d := by
      change S.left (S.right (S.right d)) = S.left d
      rw [C.pairInvolutive d]
    rw [← onFace]
    exact (data.outerFace (S.right d)).mpr move.2.2.1

/-- A surviving dart at the vertex of `facePerm S d` sees the successor of `facePerm S d`. -/
theorem end_second (data : OpenSelectorData S C outer marked) (w : PairSurvivor (move.secondEnd C) (move.secondTip C))
    (atP : S.left.SameCycle (move.origin C w) (facePerm S d)) :
    ∃ h : S.left (facePerm S d) ≠ S.right d ∧ S.left (facePerm S d) ≠ d ∧
        S.left (facePerm S d) ≠ S.right (facePerm S d) ∧ S.left (facePerm S d) ≠ facePerm S d,
      (move.after C).left.SameCycle w (move.survivor C (S.left (facePerm S d)) h) ∧
        outer (S.left (facePerm S d)) := by
  have rot := left_ends C move
  have keep := move.origin_keep C w
  have notA : S.left (facePerm S d) ≠ S.right d := by
    intro h
    have cyc : TwoDartCycle S.left (facePerm S d) := ⟨rot.2.2.2.2.2.2.1.symm, rfl, by rw [h]; exact rot.1⟩
    rcases (TwoDartCycle.sameCycle_iff cyc).mp atP.symm with h' | h'
    · exact keep.2.2.2 h'
    · exact keep.1 (h'.trans h)
  refine ⟨⟨notA, rot.2.2.2.2.2.2.2, rot.2.2.2.2.2.1, rot.2.2.2.2.2.2.1⟩, ?_, ?_⟩
  · apply ((FirstReturnOnEmbedding.sameCycle_iff S.left _ _ (move.origin C).injective
      (move.after_left_firstReturn C) _ _).mp)
    exact atP.trans TwoDartCycle.sameCycle_next
  · have onFace : (facePerm S) (S.right (facePerm S d)) = S.left (facePerm S d) := by
      change S.left (S.right (S.right (facePerm S d))) = S.left (facePerm S d)
      rw [C.pairInvolutive]
    rw [← onFace]
    exact (data.outerFace _).mpr move.2.2.2.1

include move in
/-- The two darts of the bigon are not on the outer face (the bigon is black). -/
theorem bigon_not_outer (data : OpenSelectorData S C outer marked) :
    ¬ outer d ∧ ¬ outer (facePerm S d) := by
  have notD : ¬ outer d := fun h => by
    have white := data.outerWhite d h
    rw [move.2.1] at white
    exact Bool.noConfusion white
  exact ⟨notD, fun h => notD ((data.outerFace d).mp h)⟩

include C move in
/-- Every removed dart lies at one of the two ends of the bigon. -/
theorem removed_at_end (z : D) (removed : ¬(z ≠ S.right d ∧ z ≠ d ∧ z ≠ S.right (facePerm S d) ∧ z ≠ facePerm S d)) :
    S.left.SameCycle z d ∨ S.left.SameCycle z (facePerm S d) := by
  have rot := left_ends C move
  have cases : z = S.right d ∨ z = d ∨ z = S.right (facePerm S d) ∨ z = facePerm S d := by
    by_contra none
    simp only [not_or] at none
    exact removed none
  rcases cases with h | h | h | h <;> rw [h]
  · right
    have step : S.left.SameCycle (S.right d) (S.left (S.right d)) := TwoDartCycle.sameCycle_next
    rwa [rot.1] at step
  · exact Or.inl (SameCycle.refl _ _)
  · left
    have step : S.left.SameCycle (S.right (facePerm S d)) (S.left (S.right (facePerm S d))) :=
      TwoDartCycle.sameCycle_next
    rwa [rot.2.1] at step
  · exact Or.inr (SameCycle.refl _ _)

/-- **The hypotheses of the open selector after BO**, with the outer faces and the marks transported. -/
theorem cut_data (data : OpenSelectorData S C outer marked) :
    OpenSelectorData (move.cut C).map (move.cut C).colouring ((move.cut C).outerOf outer)
      ((move.cut C).MarkedOf marked) := by
  let K := move.cut C
  let split := S.faceDual.splitParallelPetal d
  let keepP : D → Prop := fun x => x ≠ S.right d ∧ x ≠ d ∧ x ≠ S.right (facePerm S d) ∧ x ≠ facePerm S d
  have sep := move.split_separate C data
  have ends := split_left_ends (d := d) C
  have notOuter := move.bigon_not_outer C data
  have vertexIff : ∀ e f : K.Dart, K.map.left.SameCycle e f ↔ S.left.SameCycle (K.flag e) (K.flag f) :=
    move.cut_vertex_iff C
  have vertex : ∀ e f, S.left.SameCycle (K.flag e) (K.flag f) → K.map.left.SameCycle e f :=
    fun e f h => (vertexIff e f).mpr h
  have faceIff : ∀ e f : K.Dart, (facePerm K.map).SameCycle e f ↔ split.left.SameCycle (K.flag e) (K.flag f) :=
    fun e f => (FirstReturnOnEmbedding.sameCycle_iff split.left _ _ (move.origin C).injective
      (move.cut_face_firstReturn C) e f).symm
  have endStep : ∀ w : K.Dart, (S.left.SameCycle (K.flag w) d ∨ S.left.SameCycle (K.flag w) (facePerm S d)) →
      ∃ g, K.map.left.SameCycle w g ∧ outer (K.flag g) := by
    rintro w (h | h)
    · obtain ⟨keep, same, hg⟩ := move.end_first C data w h
      exact ⟨_, same, hg⟩
    · obtain ⟨keep, same, hg⟩ := move.end_second C data w h
      exact ⟨_, same, hg⟩
  -- the surviving outer darts of one new component lie on one face
  have outerSame : ∀ e f, outer (K.flag e) → outer (K.flag f) → K.map.Connected e f →
      (facePerm K.map).SameCycle e f := by
    intro e f he hf link
    have splitLink := move.split_connected_of_connected C link
    have same : (facePerm S).SameCycle (K.flag e) (K.flag f) :=
      data.outerUnique _ _ he hf (move.connected_of_split C data splitLink)
    have apart := splitParallelPetal_separated_successors (S := S.faceDual) C.faceDual d sep
    have firstSucc : (facePerm S) (S.right d) = S.left d := by
      change S.left (S.right (S.right d)) = S.left d
      rw [C.pairInvolutive d]
    have secondSucc : (facePerm S) (S.right (facePerm S d)) = S.left (facePerm S d) := by
      change S.left (S.right (S.right (facePerm S d))) = S.left (facePerm S d)
      rw [C.pairInvolutive]
    have toFirst : split.Connected (S.right (facePerm S d)) ((facePerm S) (S.right d)) := by
      rw [firstSucc]
      exact Relation.EqvGen.rel _ _ (Or.inl ends.2)
    have toSecond : split.Connected (S.right d) ((facePerm S) (S.right (facePerm S d))) := by
      rw [secondSucc]
      exact Relation.EqvGen.rel _ _ (Or.inl ends.1)
    have splitFace : split.left.SameCycle (K.flag e) (K.flag f) := by
      apply splitParallelPetal_sameVertex_of_noCross (S := S.faceDual) d move.1 (move.origin_keep C e).2.1
        (move.origin_keep C e).2.2.2
      · exact fun h => apart (split.connected_of_left_sameCycle h)
      · exact same
      · rintro ⟨h₁, h₂⟩
        apply sep
        refine Relation.EqvGen.trans _ _ _ toSecond (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (split.connected_of_left_sameCycle h₂)) ?_)
        refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ splitLink) ?_
        exact Relation.EqvGen.trans _ _ _ (split.connected_of_left_sameCycle h₁)
          (Relation.EqvGen.symm _ _ toFirst)
      · rintro ⟨h₁, h₂⟩
        apply sep
        refine Relation.EqvGen.trans _ _ _ toSecond (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (split.connected_of_left_sameCycle h₁)) ?_)
        refine Relation.EqvGen.trans _ _ _ splitLink ?_
        exact Relation.EqvGen.trans _ _ _ (split.connected_of_left_sameCycle h₂)
          (Relation.EqvGen.symm _ _ toFirst)
    exact (faceIff e f).mpr splitFace
  -- every new component reaches a surviving outer dart
  have outerReach : ∀ e : K.Dart, ∃ f, K.map.Connected e f ∧ outer (K.flag f) := by
    intro e
    let Q : D → Prop := fun z => (∃ w : K.Dart, K.flag w = z ∧ K.map.Connected e w) ∨
      (∃ g : K.Dart, K.map.Connected e g ∧ outer (K.flag g))
    have firstOfKeep : ∀ z, ¬ keepP z → ¬ ∃ w : K.Dart, K.flag w = z ∧ K.map.Connected e w := by
      rintro z hz ⟨w, rfl, -⟩
      exact hz (move.origin_keep C w)
    have invLeft : ∀ z, Q (S.left z) ↔ Q z := by
      intro z
      constructor
      · rintro (⟨w, hw, link⟩ | far)
        · by_cases hz : keepP z
          · refine Or.inl ⟨move.survivor C z hz, rfl, Relation.EqvGen.trans _ _ _ link
              (Relation.EqvGen.symm _ _ (K.map.connected_of_left_sameCycle (vertex _ _ ?_)))⟩
            rw [hw]
            exact TwoDartCycle.sameCycle_next
          · have atEnd := move.removed_at_end C z hz
            have wAt : S.left.SameCycle (K.flag w) d ∨ S.left.SameCycle (K.flag w) (facePerm S d) := by
              rw [hw]
              exact atEnd.imp (fun h => TwoDartCycle.sameCycle_next.symm.trans h)
                (fun h => TwoDartCycle.sameCycle_next.symm.trans h)
            obtain ⟨g, same, hg⟩ := endStep w wAt
            exact Or.inr ⟨g, Relation.EqvGen.trans _ _ _ link (K.map.connected_of_left_sameCycle same), hg⟩
        · exact Or.inr far
      · rintro (⟨w, hw, link⟩ | far)
        · by_cases hz : keepP (S.left z)
          · refine Or.inl ⟨move.survivor C (S.left z) hz, rfl, Relation.EqvGen.trans _ _ _ link
              (K.map.connected_of_left_sameCycle (vertex _ _ ?_))⟩
            rw [hw]
            exact TwoDartCycle.sameCycle_next
          · have atEnd := move.removed_at_end C (S.left z) hz
            have wAt : S.left.SameCycle (K.flag w) d ∨ S.left.SameCycle (K.flag w) (facePerm S d) := by
              rw [hw]
              exact atEnd.imp (fun h => TwoDartCycle.sameCycle_next.trans h)
                (fun h => TwoDartCycle.sameCycle_next.trans h)
            obtain ⟨g, same, hg⟩ := endStep w wAt
            exact Or.inr ⟨g, Relation.EqvGen.trans _ _ _ link (K.map.connected_of_left_sameCycle same), hg⟩
        · exact Or.inr far
    have invRight : ∀ z, Q (S.right z) ↔ Q z := by
      intro z
      have inv := C.pairInvolutive
      by_cases hz : keepP z
      · constructor
        · rintro (⟨w, hw, link⟩ | far)
          · refine Or.inl ⟨K.map.right w, ?_, Relation.EqvGen.trans _ _ _ link
              (Relation.EqvGen.rel _ _ (Or.inr rfl))⟩
            rw [K.mate, hw, inv]
          · exact Or.inr far
        · rintro (⟨w, hw, link⟩ | far)
          · refine Or.inl ⟨K.map.right w, ?_, Relation.EqvGen.trans _ _ _ link
              (Relation.EqvGen.rel _ _ (Or.inr rfl))⟩
            rw [K.mate, hw]
          · exact Or.inr far
      · have hr : ¬ keepP (S.right z) := by
          intro h
          apply hz
          refine ⟨fun h' => h.2.1 ?_, fun h' => h.1 ?_, fun h' => h.2.2.2 ?_, fun h' => h.2.2.1 ?_⟩
          · rw [h', inv]
          · rw [h']
          · rw [h', inv]
          · rw [h']
        constructor
        · rintro (first | far)
          · exact absurd first (firstOfKeep _ hr)
          · exact Or.inr far
        · rintro (first | far)
          · exact absurd first (firstOfKeep _ hz)
          · exact Or.inr far
    obtain ⟨o, link, ho⟩ := data.outerExists (K.flag e)
    have start : Q (K.flag e) := Or.inl ⟨e, rfl, Relation.EqvGen.refl _⟩
    rcases (iff_of_connected_of_invariant invLeft invRight link).mp start with ⟨w, hw, link'⟩ | far
    · exact ⟨w, link', by rw [hw]; exact ho⟩
    · exact far
  -- every vertex with an original mark lies on a new outer face
  have markReach : ∀ e : K.Dart, marked (K.flag e) → ∃ f, K.map.left.SameCycle e f ∧ K.outerOf outer f := by
    intro e hm
    obtain ⟨g, same, hg⟩ := data.markedOuter (K.flag e) hm
    by_cases keep : keepP g
    · exact ⟨move.survivor C g keep, vertex _ _ same, _, SameCycle.refl _ _, hg⟩
    · have cases : g = S.right d ∨ g = d ∨ g = S.right (facePerm S d) ∨ g = facePerm S d := by
        by_contra none
        simp only [not_or] at none
        exact keep none
      have rot := left_ends C move
      rcases cases with h | h | h | h
      · have atEnd : S.left.SameCycle (K.flag e) (facePerm S d) := by
          have step : S.left.SameCycle (S.right d) (S.left (S.right d)) := TwoDartCycle.sameCycle_next
          rw [rot.1] at step
          rw [← h] at step
          exact same.trans step
        obtain ⟨g', same', hg'⟩ := endStep e (Or.inr atEnd)
        exact ⟨g', same', g', SameCycle.refl _ _, hg'⟩
      · exact absurd (h ▸ hg) notOuter.1
      · have atEnd : S.left.SameCycle (K.flag e) d := by
          have step : S.left.SameCycle (S.right (facePerm S d)) (S.left (S.right (facePerm S d))) :=
            TwoDartCycle.sameCycle_next
          rw [rot.2.1] at step
          rw [← h] at step
          exact same.trans step
        obtain ⟨g', same', hg'⟩ := endStep e (Or.inl atEnd)
        exact ⟨g', same', g', SameCycle.refl _ _, hg'⟩
      · exact absurd (h ▸ hg) notOuter.2
  exact K.data_of data vertex outerSame outerReach markReach (move.cut_plane C data.plane (move.parallel C data))

/-- The marks after BO are the old ones. -/
theorem cut_markedOf_iff (data : OpenSelectorData S C outer marked) (e : (move.cut C).Dart) :
    (move.cut C).MarkedOf marked e ↔ marked ((move.cut C).flag e) := by
  constructor
  · rintro ⟨f, same, hf⟩
    exact (iff_of_sameCycle_of_invariant data.markedVertex ((move.cut_vertex_iff C e f).mp same)).mp hf
  · exact fun h => ⟨e, SameCycle.refl _ _, h⟩

/-- **The faces after BO**: two surviving darts lie on one face exactly when they lay on one face and on the same
side of the bigon; the outer face splits into its two sides, the other faces are the old ones. -/
theorem cut_face_iff (data : OpenSelectorData S C outer marked) (e f : (move.cut C).Dart) :
    (facePerm (move.cut C).map).SameCycle e f ↔
      (facePerm S).SameCycle ((move.cut C).flag e) ((move.cut C).flag f) ∧
        (BigonSide S d ((move.cut C).flag e) ↔ BigonSide S d ((move.cut C).flag f)) := by
  let split := S.faceDual.splitParallelPetal d
  have sep := move.split_separate C data
  have ends := split_left_ends (d := d) C
  have faceIff : (facePerm (move.cut C).map).SameCycle e f ↔
      split.left.SameCycle ((move.cut C).flag e) ((move.cut C).flag f) :=
    (FirstReturnOnEmbedding.sameCycle_iff split.left _ _ (move.origin C).injective
      (move.cut_face_firstReturn C) e f).symm
  have sideIff : ∀ g : (move.cut C).Dart, BigonSide S d ((move.cut C).flag g) ↔
      split.Connected (S.right d) ((move.cut C).flag g) := fun g => by
    have keep := move.origin_keep C g
    unfold BigonSide
    rw [show Equiv.swap d (facePerm S d) ((move.cut C).flag g) = (move.cut C).flag g from
      Equiv.swap_apply_of_ne_of_ne keep.2.1 keep.2.2.2]
  have firstSucc : (facePerm S) (S.right d) = S.left d := by
    change S.left (S.right (S.right d)) = S.left d
    rw [C.pairInvolutive d]
  have secondSucc : (facePerm S) (S.right (facePerm S d)) = S.left (facePerm S d) := by
    change S.left (S.right (S.right (facePerm S d))) = S.left (facePerm S d)
    rw [C.pairInvolutive]
  have toFirst : split.Connected (S.right (facePerm S d)) ((facePerm S) (S.right d)) := by
    rw [firstSucc]
    exact Relation.EqvGen.rel _ _ (Or.inl ends.2)
  have toSecond : split.Connected (S.right d) ((facePerm S) (S.right (facePerm S d))) := by
    rw [secondSucc]
    exact Relation.EqvGen.rel _ _ (Or.inl ends.1)
  rw [faceIff, sideIff e, sideIff f]
  constructor
  · intro same
    refine ⟨splitParallelPetal_sameVertex (S := S.faceDual) C.faceDual d move.1 (move.parallel C data) same, ?_⟩
    have link := split.connected_of_left_sameCycle same
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h link,
      fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ link)⟩
  · rintro ⟨same, sides⟩
    have apart := splitParallelPetal_separated_successors (S := S.faceDual) C.faceDual d sep
    apply splitParallelPetal_sameVertex_of_noCross (S := S.faceDual) d move.1 (move.origin_keep C e).2.1
      (move.origin_keep C e).2.2.2
    · exact fun h => apart (split.connected_of_left_sameCycle h)
    · exact same
    · rintro ⟨h₁, h₂⟩
      have onSecond : split.Connected (S.right d) ((move.cut C).flag f) :=
        Relation.EqvGen.trans _ _ _ toSecond (Relation.EqvGen.symm _ _ (split.connected_of_left_sameCycle h₂))
      have onFirst : split.Connected (S.right (facePerm S d)) ((move.cut C).flag e) :=
        Relation.EqvGen.trans _ _ _ toFirst (Relation.EqvGen.symm _ _ (split.connected_of_left_sameCycle h₁))
      exact sep (Relation.EqvGen.trans _ _ _ (sides.mpr onSecond) (Relation.EqvGen.symm _ _ onFirst))
    · rintro ⟨h₁, h₂⟩
      have onSecond : split.Connected (S.right d) ((move.cut C).flag e) :=
        Relation.EqvGen.trans _ _ _ toSecond (Relation.EqvGen.symm _ _ (split.connected_of_left_sameCycle h₁))
      have onFirst : split.Connected (S.right (facePerm S d)) ((move.cut C).flag f) :=
        Relation.EqvGen.trans _ _ _ toFirst (Relation.EqvGen.symm _ _ (split.connected_of_left_sameCycle h₂))
      exact sep (Relation.EqvGen.trans _ _ _ (sides.mp onSecond) (Relation.EqvGen.symm _ _ onFirst))

omit [Fintype D] in
include C move in
/-- The side of the second dart of the bigon, read in the split at `d`. -/
theorem bigonSide_second_iff (m : D) :
    BigonSide S (facePerm S d) m ↔ (S.faceDual.splitParallelPetal d).Connected (S.right (facePerm S d))
      (Equiv.swap d (facePerm S d) m) := by
  unfold BigonSide
  have same : S.faceDual.splitParallelPetal (facePerm S d) = S.faceDual.splitParallelPetal d :=
    splitParallelPetal_other_end (S := S.faceDual) d move.1
  rw [same, show facePerm S (facePerm S d) = d from move.1.second_to_first, Equiv.swap_comm]

/-- **Each side of the outer bigon keeps a mark** (the clause of BO): after the move every surviving dart of the old
component of the bigon is joined to a surviving marked dart, so no unmarked component is left in the outer face. -/
theorem cut_side_marked (data : OpenSelectorData S C outer marked) (e : (move.cut C).Dart)
    (link : S.Connected ((move.cut C).flag e) d) :
    ∃ f, (move.cut C).map.Connected e f ∧ marked ((move.cut C).flag f) := by
  let split := S.faceDual.splitParallelPetal d
  let τ := Equiv.swap d (facePerm S d)
  let keepP : D → Prop := fun x => x ≠ S.right d ∧ x ≠ d ∧ x ≠ S.right (facePerm S d) ∧ x ≠ facePerm S d
  have sep := move.split_separate C data
  have ends := split_left_ends (d := d) C
  have rot := left_ends C move
  have inv := C.pairInvolutive
  have keep_e := move.origin_keep C e
  have fixE : Equiv.swap d (facePerm S d) ((move.cut C).flag e) = (move.cut C).flag e :=
    Equiv.swap_apply_of_ne_of_ne keep_e.2.1 keep_e.2.2.2
  have reach : ∀ x (h : keepP x), split.Connected (move.origin C e) x →
      ∃ f, (move.cut C).map.Connected e f ∧ (move.cut C).flag f = x := fun x h l =>
    ⟨move.survivor C x h, move.connected_of_split_connected C (v := move.survivor C x h) l, rfl⟩
  have removedCases : ∀ m, ¬ keepP m → m = S.right d ∨ m = d ∨ m = S.right (facePerm S d) ∨ m = facePerm S d := by
    intro m hm
    by_contra none
    simp only [not_or] at none
    exact hm none
  have markedOfLeft : ∀ x, marked x → marked (S.left x) := fun x h => (data.markedVertex x).mpr h
  have eToB : split.Connected (facePerm S d) (S.right (facePerm S d)) := Relation.EqvGen.rel _ _ (Or.inr rfl)
  have dToA : split.Connected d (S.right d) := Relation.EqvGen.rel _ _ (Or.inr rfl)
  rcases move.side_of_connected C link with sideE | sideE <;> rw [fixE] at sideE
  · -- the side of the first edge: its mark is a surviving dart of the side or the vertex of `facePerm S d`
    obtain ⟨m, hm, sm⟩ := move.2.2.2.2.1
    change split.Connected (S.right d) (τ m) at sm
    have markedFirst : marked (S.right d) → ∃ f, (move.cut C).map.Connected e f ∧ marked ((move.cut C).flag f) := by
      intro ha
      by_cases ky : keepP (S.left (facePerm S d))
      · obtain ⟨f, conn, hf⟩ := reach _ ky (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ sideE)
          (Relation.EqvGen.rel _ _ (Or.inl ends.1)))
        refine ⟨f, conn, ?_⟩
        rw [hf, ← rot.1]
        exact markedOfLeft _ (markedOfLeft _ ha)
      · have two : S.left (facePerm S d) = S.right d := by
          by_contra hy
          exact ky ⟨hy, rot.2.2.2.2.2.2.2, rot.2.2.2.2.2.1, rot.2.2.2.2.2.2.1⟩
        rcases move.side_small_first C two sideE with h | h
        · exact absurd h keep_e.1
        · exact absurd h keep_e.2.1
    by_cases km : keepP m
    · have fixM : τ m = m := Equiv.swap_apply_of_ne_of_ne km.2.1 km.2.2.2
      rw [fixM] at sm
      obtain ⟨f, conn, hf⟩ := reach m km (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ sideE) sm)
      exact ⟨f, conn, hf ▸ hm⟩
    · rcases removedCases m km with h | h | h | h
      · exact markedFirst (h ▸ hm)
      · rw [h, show τ d = facePerm S d from Equiv.swap_apply_left _ _] at sm
        exact absurd (Relation.EqvGen.trans _ _ _ sm eToB) sep
      · rw [h, show τ (S.right (facePerm S d)) = S.right (facePerm S d) from
          Equiv.swap_apply_of_ne_of_ne (bigon_distinct C move.1).2.2.1 (bigon_distinct C move.1).2.2.2.2.2] at sm
        exact absurd sm sep
      · apply markedFirst
        have hm' : marked (S.left (S.right d)) := by rw [rot.1, ← h]; exact hm
        exact (data.markedVertex _).mp hm'
  · -- the side of the second edge: its mark is a surviving dart of the side or the vertex of `d`
    obtain ⟨m, hm, sm⟩ := move.2.2.2.2.2
    rw [move.bigonSide_second_iff C] at sm
    change split.Connected (S.right (facePerm S d)) (τ m) at sm
    have markedSecond : marked (S.right (facePerm S d)) →
        ∃ f, (move.cut C).map.Connected e f ∧ marked ((move.cut C).flag f) := by
      intro hb
      by_cases kx : keepP (S.left d)
      · obtain ⟨f, conn, hf⟩ := reach _ kx (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ sideE)
          (Relation.EqvGen.rel _ _ (Or.inl ends.2)))
        refine ⟨f, conn, ?_⟩
        rw [hf, ← rot.2.1]
        exact markedOfLeft _ (markedOfLeft _ hb)
      · have two : S.left d = S.right (facePerm S d) := by
          by_contra hx
          exact kx ⟨rot.2.2.1, rot.2.2.2.1, hx, rot.2.2.2.2.1⟩
        rcases move.side_small_second C two sideE with h | h
        · exact absurd h keep_e.2.2.1
        · exact absurd h keep_e.2.2.2
    by_cases km : keepP m
    · have fixM : τ m = m := Equiv.swap_apply_of_ne_of_ne km.2.1 km.2.2.2
      rw [fixM] at sm
      obtain ⟨f, conn, hf⟩ := reach m km (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ sideE) sm)
      exact ⟨f, conn, hf ▸ hm⟩
    · rcases removedCases m km with h | h | h | h
      · rw [h, show τ (S.right d) = S.right d from
          Equiv.swap_apply_of_ne_of_ne (bigon_distinct C move.1).1 (bigon_distinct C move.1).2.2.2.1.symm] at sm
        exact absurd (Relation.EqvGen.symm _ _ sm) sep
      · apply markedSecond
        have hm' : marked (S.left (S.right (facePerm S d))) := by rw [rot.2.1, ← h]; exact hm
        exact (data.markedVertex _).mp hm'
      · exact markedSecond (h ▸ hm)
      · rw [h, show τ (facePerm S d) = d from Equiv.swap_apply_right _ _] at sm
        exact absurd (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ sm dToA)) sep

end OuterBigonAt

end SymPlGH.Decision.Even.Open
