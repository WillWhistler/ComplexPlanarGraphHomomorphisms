module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixWeightedPathTransfer

/-!
# Weighted path sums

A path with `n` internal weighted junctions has `n + 1` edge
blocks. Summing the junction colours gives the `(left, right)`
entry of `B (diag D · B)^n`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators Matrix

/-- Weight of one assignment to the internal junctions of a path. -/
def weightedPathAssignmentWeight
    {R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Fin d → R) (D : Fin d → R) :
    (n : ℕ) → Fin d → Fin d → (Fin n → Fin d) → R
  | 0, left, right, _ => B left right
  | n + 1, left, right, junctions =>
      B left (junctions 0) * D (junctions 0) *
        weightedPathAssignmentWeight B D n
          (junctions 0) right (Fin.tail junctions)

/-- Sum over every assignment of the internal junctions. -/
noncomputable def weightedPathAssignmentSum
    {R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Fin d → R) (D : Fin d → R)
    (n : ℕ) (left right : Fin d) : R :=
  ∑ junctions : Fin n → Fin d,
    weightedPathAssignmentWeight B D n left right junctions

/-- The weighted path sum of length zero is the matrix entry. -/
@[simp] theorem weightedPathAssignmentSum_zero
    {R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Fin d → R) (D : Fin d → R)
    (left right : Fin d) :
    weightedPathAssignmentSum B D 0 left right =
      B left right := by
  simp [weightedPathAssignmentSum,
    weightedPathAssignmentWeight]

end SymPlGH.Problem.GraphMatrix
