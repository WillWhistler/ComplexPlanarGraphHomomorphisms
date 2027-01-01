module

public import SymPlGH.Source.Checkerboard.CheckerboardMoveOrbitJoins

/-!
# The third chart of a degree-two move remains live

The two preceding black flags give the three consecutive
host spokes of the move. The far chart and its paired flag
both survive, on their original shores.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open Equiv Equiv.Perm Permutation Relation

variable {D : Type*}
variable {S : PermutationSystem D} (M : S.DegreeTwoCut)

abbrev CheckerboardDegreeTwoHostCharts.face := S.left * S.right
open CheckerboardDegreeTwoHostCharts
abbrev prior (d : D) := (face (S := S)).symm d

/-- The adjacent black corner at the previous chart uses the
opposite end of the second degree-two edge. -/
theorem previousBlackChart_eq_secondMate : prior (S := S) M.dart = M.secondMate := by
  let b := prior (S := S) M.dart
  have turns : S.left (S.right b) = M.dart := (face (S := S)).apply_symm_apply M.dart
  have mate : S.right b = M.nextDart := S.left.injective (turns.trans M.eligible.1.second_to_first.symm)
  exact (M.colouring.pairInvolutive b).symm.trans (congrArg S.right mate)

variable [Fintype D]

variable [DecidableEq D]

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
