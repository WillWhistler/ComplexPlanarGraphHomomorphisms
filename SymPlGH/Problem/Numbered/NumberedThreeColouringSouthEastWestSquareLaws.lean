module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringSouthColumnIndex
/-!
# Pointwise square laws for the cap-erased south return

The first-return permutation on east/west ports is the square of the
all-signal south return. These four laws give its exact successor on
each valid lower-triangular cell.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open Equiv Equiv.Perm
open SymPlGH.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

private theorem square_apply
    {α : Type*} (permutation : Equiv.Perm α)
    (first middle last : α)
    (hfirst : permutation first = middle)
    (hsecond : permutation middle = last) :
    (permutation ^ 2) first = last := by
  simp [pow_succ', Equiv.Perm.mul_apply, hfirst, hsecond]

end SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
