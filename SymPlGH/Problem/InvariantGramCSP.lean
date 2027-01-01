module

public import SymPlGH.Problem.CSP
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-constraint CSP realization of a Gram matrix

Each binary Gram occurrence becomes two copies of one table. They
share a private tuple of variables, with one independent tuple per
occurrence. The partition identity includes loops, repeated scopes,
isolated variables, nullary private tuples and empty instances.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators

variable {K : Type*} [CommSemiring K]
  {V C : Type} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C]
  {d m : ℕ}

/-- Separate old assignments from the private tuple at each Gram
occurrence. -/
def gramAssignmentEquiv :
    ((V ⊕ (C × Fin m)) → Fin d) ≃
      (V → Fin d) × (C → Fin m → Fin d) :=
  (Equiv.sumArrowEquivProdArrow V (C × Fin m) (Fin d)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry C (Fin m) (Fin d)))

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
/-- The Gram assignment equivalence reads old vertices from the assignment. -/
@[simp] theorem gramAssignmentEquiv_old
    (assignment : (V ⊕ (C × Fin m)) → Fin d)
    (vertex : V) :
    (gramAssignmentEquiv (V := V) (C := C) (m := m) (d := d)
      assignment).1 vertex =
        assignment (Sum.inl vertex) := rfl

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
/-- The Gram assignment equivalence reads private ports from the assignment. -/
@[simp] theorem gramAssignmentEquiv_private
    (assignment : (V ⊕ (C × Fin m)) → Fin d)
    (occurrence : C) (port : Fin m) :
    (gramAssignmentEquiv (V := V) (C := C) (m := m) (d := d)
      assignment).2 occurrence port =
        assignment (Sum.inr (occurrence, port)) := rfl

end SymPlGH.Problem
