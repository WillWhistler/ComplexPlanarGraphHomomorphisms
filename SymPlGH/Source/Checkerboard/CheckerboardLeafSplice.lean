module

public import SymPlGH.Source.Checkerboard.CheckerboardLeafCut

/-!
# The leaf move on retained darts

The base loses two consecutive darts. The rotation skips those
two slots, while the face rotation skips the same leaf passage.
When the input is exhausted the retained dart carrier is empty.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.LeafCut

open Equiv Equiv.Perm Permutation

variable {D : Type*} [Fintype D] [DecidableEq D] {S : PermutationSystem D} (M : S.LeafCut)

omit [DecidableEq D] in
/-- No survivor has the leaf dart as origin. -/
theorem origin_ne_dart (z : M.Survivor) : M.origin z ≠ M.dart :=
  fun eq => z.prop.2 (Subtype.ext eq)

omit [DecidableEq D] in
/-- No survivor has the first mate as origin. -/
theorem origin_ne_firstMate (z : M.Survivor) : M.origin z ≠ M.firstMate :=
  fun eq => z.prop.1 (Subtype.ext eq)

omit [DecidableEq D] in
/-- No survivor has the next dart as origin. -/
theorem origin_ne_next (z : M.Survivor) : M.origin z ≠ M.nextDart := z.val.prop.1

omit [DecidableEq D] in
/-- No survivor has the second mate as origin. -/
theorem origin_ne_secondMate (z : M.Survivor) : M.origin z ≠ M.secondMate := z.val.prop.2

/-- Exactly the four indicated addresses leave the diagram. -/
def erased : List D := [M.dart, M.nextDart, M.firstMate, M.secondMate]

/-- The surviving darts of the leaf move are the original darts not erased. -/
def survivorEquiv : M.Survivor ≃ {d // d ∉ M.erased} where
  toFun z := ⟨M.origin z, by
    simp [erased, M.origin_ne_dart z, M.origin_ne_next z, M.origin_ne_firstMate z,
      M.origin_ne_secondMate z]⟩
  invFun d :=
    let avoid : d.val ≠ M.dart ∧ d.val ≠ M.nextDart ∧ d.val ≠ M.firstMate ∧
      d.val ≠ M.secondMate := by simpa [erased] using d.prop
    ⟨⟨d.val, avoid.2.1, avoid.2.2.2⟩, fun eq => avoid.2.2.1 (congrArg Subtype.val eq),
      fun eq => avoid.1 (congrArg Subtype.val eq)⟩
  left_inv z := Subtype.ext (Subtype.ext rfl)
  right_inv d := Subtype.ext rfl

/-- The successor after erasing the mate pair at the base. -/
def spliceTarget (d : D) : D :=
  if d = M.firstMate then S.left M.secondMate else d

/-- The left successor of a survivor is the splice target of its old left successor. -/
theorem origin_after_left (z : M.Survivor) :
    M.origin (M.after.left z) = M.spliceTarget (S.left (M.origin z)) := by
  have original : (M.afterDisk.left z.val).val = S.left (M.origin z) :=
    (M.afterDisk_left z.val).trans (splitParallelPetal_rotation_other M.dart M.eligible.1 (M.origin z)
      (M.origin_ne_dart z) (M.origin_ne_next z) (M.origin_ne_firstMate z) (M.origin_ne_secondMate z))
  have read : M.afterDisk.left z.val = M.attachment ↔ S.left (M.origin z) = M.firstMate := by
    constructor
    · intro eq
      exact original.symm.trans (congrArg Subtype.val eq)
    · intro eq
      exact Subtype.ext (original.trans eq)
  have formula := erasePair_apply_val_of_second_fixed M.afterDisk.left M.attachment M.tip
    M.attachment_ne_tip M.tip_fixed z
  change (M.after.left z).val = _ at formula
  unfold spliceTarget
  by_cases hit : S.left (M.origin z) = M.firstMate
  · rw [ite_eq_left (read.mpr hit)] at formula
    rw [ite_eq_left hit]
    exact (congrArg Subtype.val formula).trans M.attachment_next
  · rw [ite_eq_right (fun eq => hit (read.mp eq))] at formula
    rw [ite_eq_right hit]
    exact (congrArg Subtype.val formula).trans original

/-- The right successor of a survivor is its old right successor. -/
theorem origin_after_right (z : M.Survivor) :
    M.origin (M.after.right z) = S.right (M.origin z) := by
  have one := erasePair_paired_apply_val M.afterDisk.right M.attachment M.tip M.attachment_ne_tip
    M.attachment_paired M.afterDisk_involutive z
  exact (congrArg Subtype.val one).trans
    (M.split.contractNonloopEdge_right_apply_val M.nextDart M.secondMate M.secondMate_ne_next.symm M.disk_pair
      M.colouring.pairInvolutive z.val)

/-- The face successor of a survivor is the splice target of its old face successor. -/
theorem origin_after_face (z : M.Survivor) :
    M.origin ((M.after.left * M.after.right) z) =
      M.spliceTarget ((S.left * S.right) (M.origin z)) := by
  rw [Equiv.Perm.mul_apply, M.origin_after_left, M.origin_after_right]
  rfl

omit [Fintype D] [DecidableEq D] in
/-- The face successor of the first mate is the next dart. -/
theorem face_firstMate : (S.left * S.right) M.firstMate = M.nextDart :=
  congrArg S.left (M.colouring.pairInvolutive M.dart)

omit [Fintype D] [DecidableEq D] in
/-- The first mate and the successor of the second mate share a face. -/
theorem baseExit_face : (S.left * S.right).SameCycle M.firstMate (S.left M.secondMate) := by
  apply sameCycle_apply_right.mpr
  exact Eq.mp (congrArg ((S.left * S.right).SameCycle M.firstMate) M.face_firstMate)
    TwoDartCycle.sameCycle_next

omit [Fintype D] [DecidableEq D] in
/-- The first mate and the vertex successor of the second mate lie at the same vertex. -/
theorem baseExit_vertex : S.left.SameCycle M.firstMate (S.left M.secondMate) := by
  apply sameCycle_apply_right.mpr
  exact Eq.mp (congrArg (S.left.SameCycle M.firstMate) M.eligible.2.2.1) TwoDartCycle.sameCycle_next

/-- Both colours are inherited at their original addresses. -/
def afterColouring : M.after.CheckerboardColouring where
  shore d := M.colouring.shore (M.origin d)
  faceColour d := M.colouring.faceColour (M.origin d)
  pairInvolutive d := by
    apply M.origin.injective
    rw [M.origin_after_right, M.origin_after_right, M.colouring.pairInvolutive]
  shoreAtVertex d := by
    rw [M.origin_after_left, spliceTarget]
    by_cases hit : S.left (M.origin d) = M.firstMate
    · rw [ite_eq_left hit, M.colouring.sameShore_of_sameVertex M.baseExit_vertex, ← hit,
        M.colouring.shoreAtVertex]
    · rw [ite_eq_right hit, M.colouring.shoreAtVertex]
  shoreAcrossEdge d := by rw [M.origin_after_right, M.colouring.shoreAcrossEdge]
  colourAtFace d := by
    rw [M.origin_after_face, spliceTarget]
    by_cases hit : (S.left * S.right) (M.origin d) = M.firstMate
    · rw [ite_eq_left hit, M.colouring.sameColour_of_sameFace M.baseExit_face, ← hit,
        M.colouring.colourAtFace]
    · rw [ite_eq_right hit, M.colouring.colourAtFace]
  colourAcrossEdge d := by rw [M.origin_after_right, M.colouring.colourAcrossEdge]

omit [Fintype D] [DecidableEq D] in
/-- The root is not the cut dart. -/
theorem root_ne_dart : M.root ≠ M.dart :=
  fun eq => M.eligible.2.1 (eq.symm ▸ SameCycle.refl S.left M.dart)

omit [Fintype D] [DecidableEq D] in
/-- The root is not the next dart. -/
theorem root_ne_next : M.root ≠ M.nextDart :=
  fun eq => M.eligible.2.1 (eq.symm ▸ TwoDartCycle.sameCycle_next)

omit [Fintype D] [DecidableEq D] in
/-- The root differs from the second mate. -/
theorem root_ne_secondMate : M.root ≠ M.secondMate := by
  intro eq
  have next : (S.left * S.right) M.dart = M.secondMate := M.eligible.2.2.1
  apply M.eligible.2.2.2
  exact Eq.mp (congrArg ((S.left * S.right).SameCycle M.dart) (next.trans eq.symm))
    TwoDartCycle.sameCycle_next

/-- If the root occupied the removed base corner, advance to the
first surviving corner of that base. -/
def afterRoot (moved : M.afterDisk.left M.attachment ≠ M.attachment) : M.Survivor :=
  if hit : M.root = M.firstMate then
    ⟨M.afterDisk.left M.attachment, moved,
      fun eq => M.attachment_ne_tip (M.afterDisk.left.injective (eq.trans M.tip_fixed.symm))⟩
  else
    M.survivorEquiv.symm ⟨M.root, by
      simp [erased, M.root_ne_dart, M.root_ne_next, M.root_ne_secondMate, hit]⟩

/-- When the attachment moves, the root after the splice originates at the splice target of the
    root. -/
theorem afterRoot_origin (moved : M.afterDisk.left M.attachment ≠ M.attachment) :
    M.origin (M.afterRoot moved) = M.spliceTarget M.root := by
  unfold afterRoot spliceTarget
  by_cases hit : M.root = M.firstMate
  · rw [dite_eq_left hit, ite_eq_left hit]
    exact M.attachment_next
  · rw [dite_eq_right hit, ite_eq_right hit]
    rfl

/-- The root and the origin of its surviving successor lie at the same old vertex. -/
theorem afterRoot_oldVertex (moved : M.afterDisk.left M.attachment ≠ M.attachment) :
    S.left.SameCycle M.root (M.origin (M.afterRoot moved)) := by
  rw [M.afterRoot_origin, spliceTarget]
  by_cases hit : M.root = M.firstMate
  · rw [ite_eq_left hit, hit]
    exact M.baseExit_vertex
  · rw [ite_eq_right hit]

/-- The root and the origin of its surviving successor lie on the same old face. -/
theorem afterRoot_oldFace (moved : M.afterDisk.left M.attachment ≠ M.attachment) :
    (S.left * S.right).SameCycle M.root (M.origin (M.afterRoot moved)) := by
  rw [M.afterRoot_origin, spliceTarget]
  by_cases hit : M.root = M.firstMate
  · rw [ite_eq_left hit, hit]
    exact M.baseExit_face
  · rw [ite_eq_right hit]

/-- Two survivors lie on the same face after the splice exactly when their origins did. -/
theorem faceSameCycle_after (moved : M.afterDisk.left M.attachment ≠ M.attachment)
    (z w : M.Survivor) :
    (M.after.left * M.after.right).SameCycle z w ↔ (S.left * S.right).SameCycle (M.origin z) (M.origin w) := by
  have h := M.afterDisk.erasePairedLeaf_face_eq M.attachment M.tip M.attachment_ne_tip
    M.attachment_paired M.afterDisk_involutive M.tip_fixed moved
  change M.after.left * M.after.right = _ at h
  rw [h, sameCycle_erasePair_iff]
  unfold afterDisk
  rw [M.split.faceSameCycle_contractNonloopEdge_iff_of_isolated M.nextDart M.secondMate _
    M.disk_pair M.colouring.pairInvolutive M.split_next_fixed M.split_secondMate_fixed]
  have fixed (d : M.Survivor) : Equiv.swap M.dart M.nextDart (M.origin d) = M.origin d :=
    Equiv.swap_apply_of_ne_of_ne (M.origin_ne_dart d) (M.origin_ne_next d)
  rw [splitParallelPetal_sameFace_iff M.colouring]
  change (S.left * S.right).SameCycle (Equiv.swap M.dart M.nextDart (M.origin z))
    (Equiv.swap M.dart M.nextDart (M.origin w)) ↔ (S.left * S.right).SameCycle (M.origin z) (M.origin w)
  rw [fixed z, fixed w]

/-- All old stars which meet the retained carrier keep their
exact orbit relation. -/
theorem vertexSameCycle_after (z w : M.Survivor) :
    M.after.left.SameCycle z w ↔ S.left.SameCycle (M.origin z) (M.origin w) := by
  have disk := M.split.contractNonloopEdge_eq_erasePairedEdge_of_second_fixed M.nextDart M.secondMate
    M.secondMate_ne_next.symm M.split_secondMate_fixed
  have start :
      M.afterDisk.left.SameCycle z.val w.val ↔ M.split.left.SameCycle (M.origin z) (M.origin w) := by
    unfold afterDisk
    rw [disk]
    exact sameCycle_erasePair_iff M.split.left M.nextDart M.secondMate M.secondMate_ne_next.symm z.val w.val
  change (erasePair M.afterDisk.left M.attachment M.tip M.attachment_ne_tip).SameCycle z w ↔ _
  rw [sameCycle_erasePair_iff, start]
  have next : S.left M.firstMate = M.secondMate := M.eligible.2.2.1
  have parallel : S.left.SameCycle M.firstMate M.secondMate :=
    Eq.mp (congrArg (S.left.SameCycle M.firstMate) next) TwoDartCycle.sameCycle_next
  have away (v : M.Survivor) : ¬M.split.left.SameCycle (M.origin v) (S.left M.firstMate) := by
    intro same
    rw [next] at same
    exact M.origin_ne_secondMate v (sameCycle_eq_of_fixed same.symm M.split_secondMate_fixed)
  have separate : ¬M.split.left.SameCycle (S.left M.firstMate) (S.left M.secondMate) := by
    intro same
    rw [next] at same
    have eq := sameCycle_eq_of_fixed same M.split_secondMate_fixed
    apply M.firstMate_ne_secondMate
    apply M.split.left.injective
    exact (splitParallelPetal_mate M.colouring M.dart).1.trans (eq.trans M.split_secondMate_fixed.symm)
  exact ⟨splitParallelPetal_sameVertex M.colouring M.dart M.eligible.1 parallel, fun same =>
    splitParallelPetal_sameVertex_of_noCross M.dart M.eligible.1 (M.origin_ne_dart z)
      (M.origin_ne_next z) separate same (fun cross => away z cross.1) (fun cross => away w cross.2)⟩

end SymPlGH.Source.PermutationSystem.LeafCut
