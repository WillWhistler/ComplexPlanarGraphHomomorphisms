module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetCode
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Value of the labelled two-centre query

The typed query code retains the ordered endpoints and the choice between
the block table and its conjugate. Its partition sum agrees with the
two-centre Gram construction on every checked source code.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators
open SymPlGH.Problem.GraphMatrix

variable {l r : ℕ}

/-- An assignment of right-shore colours is a pair of private centre
colours for each old edge occurrence. -/
def gramRightAssignmentEquiv (m r : ℕ) :
    (Fin (m * 2) → Fin r) ≃ (Fin m → Fin r × Fin r) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := m) (n := 2)).symm
      (Equiv.refl _)).trans
    ((Equiv.curry (Fin m) (Fin 2) (Fin r)).trans
      (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv (Fin r))))

/-- The first centre colour is read at copy zero. -/
@[simp] theorem gramRightAssignmentEquiv_first (m r : ℕ)
    (right : Fin (m * 2) → Fin r) (e : Fin m) :
    (gramRightAssignmentEquiv m r right e).1 =
      right (finProdFinEquiv (e, 0)) := rfl

/-- The second centre colour is read at copy one. -/
@[simp] theorem gramRightAssignmentEquiv_second (m r : ℕ)
    (right : Fin (m * 2) → Fin r) (e : Fin m) :
    (gramRightAssignmentEquiv m r right e).2 =
      right (finProdFinEquiv (e, 1)) := rfl

end SymPlGH.TwoSorted
