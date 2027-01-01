module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoReturns
public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion

/-!
# Exact contour order after a bigon move

Both contracted pairs belong to the dual row. The primal row
returns after excluding those four original darts.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open Equiv Equiv.Perm Permutation

variable {A : Type*} [Fintype A] [DecidableEq A] {S : PermutationSystem A}
variable (M : S.faceDual.DegreeTwoCut)

/-- Dual contraction preserves the primal successor as a first return. -/
theorem bigon_left_firstReturn :
    FirstReturnOnEmbedding S.left M.bigonAfter.left M.origin := by
  change FirstReturnOnEmbedding S.left (M.after.left * M.after.right) M.origin
  simpa only [S.faceDual_face M.colouring.pairInvolutive] using M.face_firstReturn

/-- The face successor first returns in the two rewired dual joins. -/
theorem bigon_face_firstReturn :
    FirstReturnOnEmbedding
      (((S.left * S.right) * swap M.firstMate M.dart) * swap M.secondMate M.nextDart)
      (M.bigonAfter.left * M.bigonAfter.right) M.origin := by
  change FirstReturnOnEmbedding _ (M.after.faceDual.left * M.after.faceDual.right) _
  rw [M.after.faceDual_face M.afterColouring.pairInvolutive]
  exact M.left_firstReturn

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
