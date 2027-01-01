module

public import SymPlGH.Source.Permutation.PermutationParallelPetalOrbits
public import SymPlGH.Source.Permutation.PermutationUnaryEdgePruning
public import SymPlGH.Source.Permutation.PermutationComponentRestriction
public import SymPlGH.Source.Permutation.PermutationCheckerboardMoveTransport

/-!
# The side of a parallel petal away from the exterior

The two original edges either enclose an empty bounded face, or
cut off a smaller connected plane map. Remove the unary edge left
by the split and root it at the successor of the old attachment. This
retains the original darts and lifts every eligible local move.
Every retained flag lies in the cut-off component of the split
(`splitParallelPetal_leaf_or_smaller_inside`), so a lifted move
avoids every flag on the other side, not only the root.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation
open scoped Classical

universe u
variable {D : Type u} [Fintype D] [DecidableEq D] {S : PermutationSystem D}

/-- A cut-off side gives the empty leaf disk at the second dart of the
petal vertex, or a smaller rooted checkerboard map whose moves lift on
the original flags. Every retained flag lies in the split component of
the first mate and is neither dart of the petal vertex. -/
theorem splitParallelPetal_leaf_or_smaller_inside (C : S.CheckerboardColouring)
    (plane : S.planarEulerMeasure = 0) (outer d : D)
    (two : TwoDartCycle S.left d) (away : ¬ S.left.SameCycle d outer)
    (parallel : S.left.SameCycle (S.right d) (S.right (S.left d)))
    (sideAway : ¬(S.splitParallelPetal d).Connected (S.right d)
      (Equiv.swap d (S.left d) outer)) :
    S.LeafMove outer (S.left d) ∨
      ∃ (E : Type u) (F : Fintype E) (I : DecidableEq E)
        (T : PermutationSystem E) (root : E),
        @Fintype.card E F < Fintype.card D ∧ Nonempty T.CheckerboardColouring ∧
          T.componentCount = 1 ∧ @planarEulerMeasure E F I T = 0 ∧
          ∃ embed : CheckerboardMoveEmbedding T root S outer, ∀ t,
            (S.splitParallelPetal d).Connected (S.right d) (embed.flag t) ∧
              embed.flag t ≠ d ∧ embed.flag t ≠ S.left d := by
  let e := S.left d
  let a := S.right d
  let b := S.right e
  let x := S.left a
  let y := S.left b
  let split := S.splitParallelPetal d
  let σ := split.left
  let φ := S.left * S.right
  let τ := Equiv.swap d e
  let comp : split.ComponentQuotient := Quotient.mk _ a
  let H := split.componentSystem comp
  let attachment : split.ComponentDarts comp := ⟨a,rfl⟩
  let tip := H.right attachment
  have mateRead : tip.val = d := C.pairInvolutive d
  have fixedTip : H.left tip = tip := by
    apply Subtype.ext
    change σ tip.val = tip.val
    rw [mateRead]
    exact (splitParallelPetal_end C d two).1
  have stepAt : (H.left attachment).val = y := (splitParallelPetal_mate C d).1
  have ne : attachment ≠ tip := fun eq =>
    C.pair_fixed_point_free d ((congrArg Subtype.val eq).trans mateRead)
  have ad : a ≠ d := C.pair_fixed_point_free d
  have ae : a ≠ e := by
    intro eq
    apply C.mate_at_differentVertex d
    change S.left.SameCycle d a
    rw [eq]
    exact TwoDartCycle.sameCycle_next
  have splitData := S.splitParallelPetal_plane_components C plane d two parallel
  have separate : ¬ split.Connected a b := splitData.2.2
  have notB (z : split.ComponentDarts comp) : z.val ≠ b := by
    intro eq
    apply separate
    have sense : (Quotient.mk _ b : split.ComponentQuotient) = Quotient.mk _ a := by
      simpa only [eq] using z.prop
    exact Quotient.exact sense.symm
  have notE (z : split.ComponentDarts comp) : z.val ≠ e := by
    intro eq
    exact notB (H.right z) (congrArg S.right eq)
  have linkA (z : split.ComponentDarts comp) : split.Connected a z.val :=
    Quotient.exact z.prop.symm
  have againstOuter (z : split.ComponentDarts comp) (notD : z.val ≠ d) :
      ¬ φ.SameCycle z.val outer := by
    intro same
    apply sideAway
    apply Relation.EqvGen.trans _ _ _ (linkA z)
    apply split.connected_of_mul_sameCycle
    apply (splitParallelPetal_sameFace_iff C d z.val (τ outer)).mpr
    have left : τ z.val = z.val := Equiv.swap_apply_of_ne_of_ne notD (notE z)
    change φ.SameCycle (τ z.val) (τ (τ outer))
    rw [left, show τ (τ outer) = outer from Equiv.swap_apply_self d e outer]
    exact same
  by_cases isolated : H.left attachment = attachment
  · left
    have yEq : y = a := stepAt.symm.trans (congrArg Subtype.val isolated)
    refine ⟨TwoDartCycle.next two, ?_, ?_, ?_⟩
    · exact fun same => away (sameCycle_apply_left.mp same)
    · change y = S.right (S.left (S.left d))
      rw [two.second_to_first]
      exact yEq
    · intro same
      apply againstOuter attachment ad
      have readdress := (sameCycle_apply_left (f := φ)).mpr same
      change φ (S.left d) = a at yEq
      simpa only [yEq] using readdress
  · right
    let root : PairSurvivor attachment tip :=
      ⟨H.left attachment, isolated, fun eq => ne (H.left.injective (eq.trans fixedTip.symm))⟩
    let T := H.erasePairedEdge attachment tip ne
    let read (z : PairSurvivor attachment tip) : D := z.val.val
    have read_inj : Function.Injective read := Subtype.val_injective.comp Subtype.val_injective
    have notAt (z : PairSurvivor attachment tip) : read z ≠ a := fun eq => z.prop.1 (Subtype.ext eq)
    have notTip (z : PairSurvivor attachment tip) : read z ≠ d := fun eq =>
      z.prop.2 (Subtype.ext (eq.trans mateRead.symm))
    have readRoot : read root = y := stepAt
    have invH : Function.Involutive H.right := split.componentRight_involutive comp C.pairInvolutive
    have pairD : H.right attachment = tip := rfl
    have faceReturn : T.left * T.right = erasePair (H.left * H.right) attachment tip ne :=
      H.erasePairedLeaf_face_eq attachment tip ne pairD invH fixedTip isolated
    have mate (z : PairSurvivor attachment tip) : read (T.right z) = S.right (read z) := by
      exact congrArg Subtype.val (erasePair_paired_apply_val H.right attachment tip ne pairD invH z)
    have vertexSplit (z w : PairSurvivor attachment tip) :
        T.left.SameCycle z w ↔ σ.SameCycle (read z) (read w) :=
      (sameCycle_erasePair_iff H.left attachment tip ne z w).trans
        (split.componentSystem_vertex_iff comp z.val w.val)
    have faceH (z w : PairSurvivor attachment tip) :
        (T.left * T.right).SameCycle z w ↔ (H.left * H.right).SameCycle z.val w.val := by
      rw [faceReturn]
      exact sameCycle_erasePair_iff _ attachment tip ne z w
    have fixedRead (z : PairSurvivor attachment tip) : τ (read z) = read z :=
      Equiv.swap_apply_of_ne_of_ne (notTip z) (notE z.val)
    have face (z w : PairSurvivor attachment tip) :
        (T.left * T.right).SameCycle z w ↔ φ.SameCycle (read z) (read w) := by
      rw [faceH, split.componentSystem_face_iff,
        splitParallelPetal_sameFace_iff C d, fixedRead, fixedRead]
    have apart : ¬σ.SameCycle x y := fun same =>
      splitParallelPetal_separated_successors C d separate (split.connected_of_left_sameCycle same)
    have awayX (z : PairSurvivor attachment tip) : ¬σ.SameCycle (read z) x := by
      intro same
      have linkB : split.Connected b x := Relation.EqvGen.rel _ _ (Or.inl (splitParallelPetal_mate C d).2)
      exact separate (Relation.EqvGen.trans _ _ _ (linkA z.val)
        (Relation.EqvGen.trans _ _ _ (split.connected_of_left_sameCycle same) (Relation.EqvGen.symm _ _ linkB)))
    have vertex (z w : PairSurvivor attachment tip) : T.left.SameCycle z w ↔ S.left.SameCycle (read z) (read w) := by
      rw [vertexSplit]
      exact ⟨splitParallelPetal_sameVertex C d two parallel, fun same =>
        splitParallelPetal_sameVertex_of_noCross d two (notTip z) (notE z.val) apart same
          (fun h => awayX z h.1) (fun h => awayX w h.2)⟩
    have vertexOuter (z : PairSurvivor attachment tip) (awayRoot : ¬T.left.SameCycle z root) :
        ¬S.left.SameCycle (read z) outer := by
      intro same
      have awayY : ¬σ.SameCycle (read z) y := fun link =>
        awayRoot ((vertexSplit z root).mpr (readRoot.symm ▸ link))
      have rootUntouched : τ outer = outer := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro eq
          exact away (eq.symm ▸ SameCycle.refl S.left d)
        · intro eq
          exact away (eq.symm ▸ TwoDartCycle.sameCycle_next)
      have linked := splitParallelPetal_sameVertex_of_noCross d two (notTip z) (notE z.val) apart same
        (fun h => awayX z h.1) (fun h => awayY h.1)
      apply sideAway
      rw [rootUntouched]
      exact Relation.EqvGen.trans _ _ _ (linkA z.val) (split.connected_of_left_sameCycle linked)
    have vertexStep (z : PairSurvivor attachment tip) (awayRoot : ¬ T.left.SameCycle z root) :
        read (T.left z) = S.left (read z) := by
      have skip : H.left z.val ≠ attachment := by
        intro hit
        apply awayRoot
        apply (sameCycle_erasePair_iff H.left attachment tip ne z root).mpr
        change H.left.SameCycle z.val (H.left attachment)
        apply sameCycle_apply_right.mpr
        exact Eq.mp (congrArg (H.left.SameCycle z.val) hit) TwoDartCycle.sameCycle_next
      have formula := erasePair_apply_val_of_second_fixed H.left attachment tip ne fixedTip z
      rw [ite_eq_right skip] at formula
      exact (congrArg Subtype.val formula).trans
        (splitParallelPetal_rotation_other d two (read z) (notTip z) (notE z.val) (notAt z) (notB z.val))
    have faceStep (z : PairSurvivor attachment tip) (awayRoot : ¬(T.left * T.right).SameCycle z root) :
        read ((T.left * T.right) z) = φ (read z) := by
      let p := H.left * H.right
      have pAt : p attachment = tip := fixedTip
      have pTip : p tip = root.val := by
        change H.left (H.right tip) = H.left attachment
        rw [invH attachment]
      have along (w v : split.ComponentDarts comp) (step : p w = v) : p.SameCycle w v :=
        Eq.mp (congrArg (p.SameCycle w) step) TwoDartCycle.sameCycle_next
      have first : p z.val ≠ attachment := by
        intro hit
        exact awayRoot ((faceH z root).mpr ((along _ _ hit).trans
          ((along _ _ pAt).trans (along _ _ pTip))))
      have second : p z.val ≠ tip := by
        intro hit
        exact awayRoot ((faceH z root).mpr ((along _ _ hit).trans (along _ _ pTip)))
      have step : read ((T.left * T.right) z) = (split.left * split.right) (read z) := by
        change read ((T.left * T.right) z) = (p z.val).val
        rw [faceReturn, erasePair_apply_of_image_ne p attachment tip ne z first second]
      have comparison := congrArg (fun r : Perm D => r (read z)) (splitParallelPetal_face_eq C d)
      change (split.left * split.right) (read z) = τ (φ (τ (read z))) at comparison
      have converted : read ((T.left * T.right) z) = τ (φ (read z)) :=
        step.trans (by simpa only [fixedRead] using comparison)
      have swapBack := congrArg τ converted
      change τ (read ((T.left * T.right) z)) = τ (τ (φ (read z))) at swapBack
      rw [fixedRead, show τ (τ (φ (read z))) = φ (read z) from Equiv.swap_apply_self d e _] at swapBack
      exact swapBack
    let compare : CheckerboardMoveEmbedding T root S outer :=
      ⟨⟨read,read_inj⟩,mate,vertex,face,vertexOuter,fun z _ => againstOuter z.val (notTip z),
        vertexStep,faceStep⟩
    let colouring : T.CheckerboardColouring := {
      shore := C.shore ∘ read
      faceColour := C.faceColour ∘ read
      pairInvolutive := erasePair_paired_involutive H.right attachment tip ne pairD invH
      shoreAtVertex := fun z => C.sameShore_of_sameVertex
        ((vertex z _).mp TwoDartCycle.sameCycle_next)
      shoreAcrossEdge := by intro z; simp only [Function.comp_apply, mate, C.shoreAcrossEdge]
      colourAtFace := fun z => C.sameColour_of_sameFace ((face z _).mp TwoDartCycle.sameCycle_next)
      colourAcrossEdge := by intro z; simp only [Function.comp_apply, mate, C.colourAcrossEdge]
    }
    have smaller : Fintype.card (PairSurvivor attachment tip) < Fintype.card D := by
      have size := card_pairSurvivor_add_two attachment tip ne
      have bound : Fintype.card (split.ComponentDarts comp) ≤ Fintype.card D :=
        Fintype.card_le_of_injective (fun z : split.ComponentDarts comp => z.val)
        (Subtype.val_injective (p := split.ComponentOrbitPredicate comp))
      omega
    have plan : H.planarEulerMeasure = 0 :=
      split.componentSystem_planar comp C.pairInvolutive C.pair_fixed_point_free splitData.1
    have counts := H.erasePairedLeaf_plane_count attachment tip ne pairD invH fixedTip isolated
    exact ⟨PairSurvivor attachment tip, inferInstance, inferInstance, T, root, smaller, ⟨colouring⟩,
      counts.2.trans (split.componentSystem_count a), counts.1.trans plan, compare,
      fun z => ⟨linkA z.val, notTip z, notE z.val⟩⟩

/-- A cut-off side gives the empty leaf disk, or a smaller rooted
checkerboard map whose moves lift on the original flags. -/
theorem splitParallelPetal_leaf_or_smaller (C : S.CheckerboardColouring)
    (plane : S.planarEulerMeasure = 0) (outer d : D)
    (two : TwoDartCycle S.left d) (away : ¬ S.left.SameCycle d outer)
    (parallel : S.left.SameCycle (S.right d) (S.right (S.left d)))
    (sideAway : ¬(S.splitParallelPetal d).Connected (S.right d)
      (Equiv.swap d (S.left d) outer)) :
    (∃ e, S.LeafMove outer e) ∨
      ∃ (E : Type u) (F : Fintype E) (I : DecidableEq E)
        (T : PermutationSystem E) (root : E),
        @Fintype.card E F < Fintype.card D ∧ Nonempty T.CheckerboardColouring ∧
          T.componentCount = 1 ∧ @planarEulerMeasure E F I T = 0 ∧
          Nonempty (CheckerboardMoveEmbedding T root S outer) :=
  (splitParallelPetal_leaf_or_smaller_inside C plane outer d two away parallel sideAway).imp
    (fun leaf => ⟨_, leaf⟩) fun ⟨E, F, I, T, root, small, colour, conn, pl, embed, _⟩ =>
      ⟨E, F, I, T, root, small, colour, conn, pl, ⟨embed⟩⟩

end SymPlGH.Source.PermutationSystem
