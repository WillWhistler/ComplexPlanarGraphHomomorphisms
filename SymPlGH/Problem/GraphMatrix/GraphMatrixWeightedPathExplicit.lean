module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixWeightedPathAssignmentSum
public import Mathlib.Tactic

/-!
# Explicit numbered weighted paths

The edge at step zero starts at the left endpoint. The edge at the
last step ends at the right endpoint. Every other endpoint is an
internal junction. This numbered product agrees with the recursive
path weight used by the matrix transfer theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The colour at the start of a step of the path: the left colour or the previous junction. -/
def weightedPathStepStart {d : ℕ}
    (n : ℕ) (left : Fin d)
    (junctions : Fin n → Fin d)
    (step : Fin (n + 1)) : Fin d :=
  if hzero : step.val = 0 then left
  else junctions ⟨step.val - 1, by omega⟩

/-- The colour at the end of a step of the path: the next junction or the right colour. -/
def weightedPathStepEnd {d : ℕ}
    (n : ℕ) (right : Fin d)
    (junctions : Fin n → Fin d)
    (step : Fin (n + 1)) : Fin d :=
  if hlast : step.val = n then right
  else junctions ⟨step.val, by omega⟩

/-- The physical product over numbered edges and internal vertices. -/
def weightedPathExplicitWeight
    {R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Fin d → R) (D : Fin d → R)
    (n : ℕ) (left right : Fin d)
    (junctions : Fin n → Fin d) : R :=
  (∏ step : Fin (n + 1),
    B (weightedPathStepStart n left junctions step)
      (weightedPathStepEnd n right junctions step)) *
    ∏ junction : Fin n, D (junctions junction)

/-- The explicit weight of a path of length zero is the matrix entry. -/
@[simp] theorem weightedPathExplicitWeight_zero
    {R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Fin d → R) (D : Fin d → R)
    (left right : Fin d)
    (junctions : Fin 0 → Fin d) :
    weightedPathExplicitWeight B D 0 left right junctions =
      B left right := by
  simp [weightedPathExplicitWeight,
    weightedPathStepStart, weightedPathStepEnd]

end SymPlGH.Problem.GraphMatrix
