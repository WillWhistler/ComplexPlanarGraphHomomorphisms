module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedUniformThickenedProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivClassAssignments
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairCodeProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivRootClasses
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivEncodedSource

/-!
# Semantics of the copied pinned source

The checked copied source uses the equality-pair writer and
retains each unary row at the first copy of its source vertex.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

variable {k l : ℕ}

/-- The first copied position of a source variable, in the checked
copied equality pair's numbering. -/
def pinnedCopiedAnchor
    (input : TwoEquivCode) (t : ℕ)
    (vertex : Fin input.val.1.val.variableCount) :
    Fin (checkedUniformThickenedPairCode input t).val.1.val.variableCount :=
  ⟨vertex.val * (t + 1), by
    rw [checkedUniformThickenedPairCode_variableCount]
    exact Nat.mul_lt_mul_of_pos_right vertex.isLt (by omega)⟩

/-- The copied anchor of a vertex has index `vertex * (t + 1)`. -/
@[simp] theorem pinnedCopiedAnchor_val
    (input : TwoEquivCode) (t : ℕ)
    (vertex : Fin input.val.1.val.variableCount) :
    (pinnedCopiedAnchor input t vertex).val =
      vertex.val * (t + 1) := rfl

end SymPlGH.Problem.GraphMatrix
