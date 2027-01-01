module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoContraction

/-!
# Literal successors in the degree-two splice

Two contractions leave the original mate of each survivor. The two
opposite stars are joined at the gaps left by their deleted darts.
Both colourings of the original checkerboard restrict to the result.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open Permutation Equiv Equiv.Perm

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} (M : S.DegreeTwoCut)

/-- The replacement of an original corner arriving at either gap. -/
def spliceTarget (target : D) : D :=
  if target = M.firstMate then S.left M.secondMate
  else if target = M.secondMate then S.left M.firstMate else target

/-- After the first contraction the remaining centre is not fixed by the vertex permutation. -/
theorem remainingCentre_moved : M.afterOne.left M.remainingCentre ≠ M.remainingCentre := by
  intro fixed
  have eq := congrArg Subtype.val fixed
  rw [M.first_remainingCentre_step] at eq
  exact M.firstMate_ne_dart (S.left.injective eq)

/-- A successor into one opposite gap bypasses to the other star.
Every successor outside those two gaps keeps its original target. -/
theorem origin_after_left (dart : M.Survivor) :
    M.origin (M.after.left dart) = M.spliceTarget (S.left (M.origin dart)) := by
  have avoidDart : S.left (M.origin dart) ≠ M.dart := by
    intro image
    exact dart.prop.2 (Subtype.ext (S.left.injective (image.trans M.eligible.1.second_to_first.symm)))
  have avoidNext : S.left (M.origin dart) ≠ M.nextDart := by
    intro image
    exact dart.val.prop.2 (S.left.injective image)
  unfold spliceTarget
  by_cases toFirst : S.left (M.origin dart) = M.firstMate
  · rw [ite_eq_left toFirst]
    have step := S.contractNonloopEdge_left_apply_val_of_successor_first M.firstMate M.dart
      M.firstMate_ne_dart dart.val toFirst (M.left_moved M.dart)
    have pointsToCentre : M.afterOne.left dart.val = M.remainingCentre := Subtype.ext step
    have endStep := M.afterOne.contractNonloopEdge_left_apply_val_of_successor_second
      M.remainingMate M.remainingCentre M.remainingMate_ne_centre dart pointsToCentre M.second_moved
    exact (congrArg Subtype.val endStep).trans M.first_remainingMate_step
  · rw [ite_eq_right toFirst]
    have step := S.contractNonloopEdge_left_apply_val_of_successor_survives M.firstMate M.dart
      M.firstMate_ne_dart dart.val toFirst avoidDart
    by_cases toSecond : S.left (M.origin dart) = M.secondMate
    · rw [ite_eq_left toSecond]
      have pointsToMate : M.afterOne.left dart.val = M.remainingMate := Subtype.ext (step.trans toSecond)
      have endStep := M.afterOne.contractNonloopEdge_left_apply_val_of_successor_first
        M.remainingMate M.remainingCentre M.remainingMate_ne_centre dart pointsToMate M.remainingCentre_moved
      exact (congrArg Subtype.val endStep).trans M.first_remainingCentre_step
    · rw [ite_eq_right toSecond]
      have avoidMate : M.afterOne.left dart.val ≠ M.remainingMate :=
        fun equal => toSecond (step.symm.trans (congrArg Subtype.val equal))
      have avoidCentre : M.afterOne.left dart.val ≠ M.remainingCentre :=
        fun equal => avoidNext (step.symm.trans (congrArg Subtype.val equal))
      have endStep := M.afterOne.contractNonloopEdge_left_apply_val_of_successor_survives
        M.remainingMate M.remainingCentre M.remainingMate_ne_centre dart avoidMate avoidCentre
      exact (congrArg Subtype.val endStep).trans step

omit [Fintype D] [DecidableEq D] in
/-- The mate of an erased dart is erased. -/
theorem mate_mem_erased {dart : D} (mem : dart ∈ M.erased) : S.right dart ∈ M.erased := by
  simp only [erased,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  rcases mem with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl (M.colouring.pairInvolutive M.dart)
  · exact Or.inr (Or.inl (M.colouring.pairInvolutive M.nextDart))

/-- The paired flag of a retained dart has the same original address. -/
theorem origin_after_right (dart : M.Survivor) :
    M.origin (M.after.right dart) = S.right (M.origin dart) := by
  have survives : S.right (M.origin dart) ∉ M.erased := by
    intro gone
    have oldGone := M.mate_mem_erased gone
    rw [M.colouring.pairInvolutive (M.origin dart)] at oldGone
    exact M.origin_not_erased dart oldGone
  let target := M.survivorEquiv.symm ⟨S.right (M.origin dart),survives⟩
  have original : M.origin target = S.right (M.origin dart) := rfl
  have inMiddle : M.afterOne.right dart.val = target.val :=
    erasePair_preserves_surviving_pair S.right M.firstMate M.dart M.firstMate_ne_dart
      dart.val target.val original.symm
  have inEnd : M.after.right dart = target :=
    erasePair_preserves_surviving_pair M.afterOne.right M.remainingMate M.remainingCentre
      M.remainingMate_ne_centre dart target inMiddle
  rw [inEnd,original]

omit [Fintype D] [DecidableEq D] in
/-- The two mates lie on the same shore. -/
theorem mates_sameShore : M.colouring.shore M.firstMate = M.colouring.shore M.secondMate := by
  simp only [firstMate,secondMate,nextDart,M.colouring.shoreAcrossEdge,M.colouring.shoreAtVertex]

/-- Both shore and face colours are read at the same original darts. -/
def afterColouring : M.after.CheckerboardColouring where
  shore dart := M.colouring.shore (M.origin dart)
  faceColour dart := M.colouring.faceColour (M.origin dart)
  pairInvolutive dart := by
    apply M.origin.injective
    rw [M.origin_after_right,M.origin_after_right,M.colouring.pairInvolutive]
  shoreAtVertex dart := by
    rw [M.origin_after_left,spliceTarget]
    by_cases first : S.left (M.origin dart) = M.firstMate
    · rw [ite_eq_left first,M.colouring.shoreAtVertex,← M.mates_sameShore,← first,M.colouring.shoreAtVertex]
    · rw [ite_eq_right first]
      by_cases second : S.left (M.origin dart) = M.secondMate
      · rw [ite_eq_left second,M.colouring.shoreAtVertex,M.mates_sameShore,← second,M.colouring.shoreAtVertex]
      · rw [ite_eq_right second,M.colouring.shoreAtVertex]
  shoreAcrossEdge dart := by rw [M.origin_after_right,M.colouring.shoreAcrossEdge]
  colourAtFace dart := M.colouring.sameColour_of_sameFace
    ((M.faceSameCycle_after _ _).mp TwoDartCycle.sameCycle_next)
  colourAcrossEdge dart := by rw [M.origin_after_right,M.colouring.colourAcrossEdge]

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
