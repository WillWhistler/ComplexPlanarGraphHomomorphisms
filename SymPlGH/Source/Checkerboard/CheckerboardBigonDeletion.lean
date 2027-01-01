module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoRoot
public import SymPlGH.Source.Permutation.PermutationCheckerboardMoveExists

/-!
# Bigon deletion is two degree-two contractions in the dual

A bounded bigon satisfies the degree-two conditions in the face dual.
After contracting the two edges there, dualizing gives the exact
primal deletion and transports the two rooted orbit references.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {D : Type*} {S : PermutationSystem D}

namespace CheckerboardColouring

/-- A bigon is the same displayed degree-two corner in the dual. -/
def bigonCut (C : S.CheckerboardColouring) {root dart : D}
    (move : S.BigonMove root dart) : S.faceDual.DegreeTwoCut :=
  ⟨root,dart,C.faceDual,move⟩

end CheckerboardColouring

namespace DegreeTwoCut

variable [Fintype D] [DecidableEq D] (M : S.faceDual.DegreeTwoCut)

/-- Return to the primal after the two dual contractions. -/
abbrev bigonAfter : PermutationSystem M.Survivor := M.after.faceDual

/-- The primal rotation is deletion of exactly the original bigon's
four darts, hence first return to the survivors in each star. -/
theorem bigonAfter_rotation_eq_erasePairs : M.bigonAfter.left =
    erasePair (erasePair S.left M.firstMate M.dart M.firstMate_ne_dart)
      M.remainingMate M.remainingCentre M.remainingMate_ne_centre := by
  change M.after.left * M.after.right = _
  rw [M.face_after_eq_erasePairs,S.faceDual_face M.colouring.pairInvolutive]

/-- Deleting a bigon keeps the number of components. -/
theorem bigonAfter_componentCount : M.bigonAfter.componentCount = S.componentCount :=
  (M.after.faceDual_componentCount M.afterColouring.pairInvolutive).trans
    (M.componentCount_after.trans (S.faceDual_componentCount M.colouring.pairInvolutive))

/-- Deleting a bigon keeps the planar Euler measure. -/
theorem bigonAfter_planarEulerMeasure : M.bigonAfter.planarEulerMeasure = S.planarEulerMeasure :=
  (M.after.faceDual_planarEulerMeasure M.afterColouring.pairInvolutive).trans
    (M.planarEulerMeasure_after.trans (S.faceDual_planarEulerMeasure M.colouring.pairInvolutive))

/-- The retained rooted face is the merge image of the old outside
face, witnessed by a surviving flag in the old outside face. -/
theorem bigonAfter_rootFace : ∃ d : M.Survivor,
    (S.left * S.right).SameCycle M.root (M.origin d) ∧
      (M.bigonAfter.left * M.bigonAfter.right).SameCycle d M.afterRoot := by
  rw [M.after.faceDual_face M.afterColouring.pairInvolutive]
  exact M.afterRoot_oldVertex

end DegreeTwoCut
end SymPlGH.Source.PermutationSystem
