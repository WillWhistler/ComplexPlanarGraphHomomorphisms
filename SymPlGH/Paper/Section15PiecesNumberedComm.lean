module

public import SymPlGH.Paper.Section15PiecesHomAssembly

/-!
# Commutation of the actions on a numbered wire

In the coordinates of the numbered wire the two actions commute by associativity,
for every choice of the passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- Left multiplication commutes with the right action through the inverse passage. -/
theorem numbered_left_right_comm (A : RegAlgebra Λ ℂ) (hA : A.Assoc) (P : RefPassage Λ Y ℂ)
    (x z : Λ → ℂ) :
    (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) * numberedRightAct A P z =
      numberedRightAct A P z * (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  (rightActM_leftMul_commute A.mul hA P.cinv x z).symm

end SymPlGH.Paper.Section15Steps
