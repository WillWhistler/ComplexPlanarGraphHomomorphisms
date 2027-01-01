module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivClassAssignments
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartite

/-!
# Typed class graph for a rectangular weighted CSP matrix

BG Lemma 10 uses the upper-right double of a rectangular matrix. The
class quotient equivalence gives the row and column labels; placing
them on their prescribed shores makes every printed class edge carry
exactly the original variable weight. The unrestricted doubled-state
sum and public numbering are treated separately.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

variable {n k l : ℕ}

/-- Directed upper-right double of a rectangular interaction table. -/
def directedRectangularMatrix
    {R : Type*} [Zero R]
    (M : Fin k → Fin l → R) :
    Fin (k + l) → Fin (k + l) → R :=
  fun i j =>
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | .inl a, .inr b => M a b
    | _, _ => 0

/-- The directed rectangular matrix has the entries of `M` from left to right. -/
@[simp] theorem directedRectangularMatrix_left_right
    {R : Type*} [Zero R]
    (M : Fin k → Fin l → R) (i : Fin k) (j : Fin l) :
    directedRectangularMatrix M
        (Fin.castAdd l i) (Fin.natAdd k j) =
      M i j := by
  change directedRectangularMatrix M
    (finSumFinEquiv (Sum.inl i))
    (finSumFinEquiv (Sum.inr j)) = M i j
  simp [directedRectangularMatrix]

/-- The directed rectangular matrix vanishes between two left states. -/
@[simp] theorem directedRectangularMatrix_left_left
    {R : Type*} [Zero R]
    (M : Fin k → Fin l → R) (i j : Fin k) :
    directedRectangularMatrix M
        (Fin.castAdd l i) (Fin.castAdd l j) = 0 := by
  change directedRectangularMatrix M
    (finSumFinEquiv (Sum.inl i))
    (finSumFinEquiv (Sum.inl j)) = 0
  simp [directedRectangularMatrix]

/-- The directed rectangular matrix vanishes from right to left. -/
@[simp] theorem directedRectangularMatrix_right_left
    {R : Type*} [Zero R]
    (M : Fin k → Fin l → R) (i : Fin l) (j : Fin k) :
    directedRectangularMatrix M
        (Fin.natAdd k i) (Fin.castAdd l j) = 0 := by
  change directedRectangularMatrix M
    (finSumFinEquiv (Sum.inr i))
    (finSumFinEquiv (Sum.inl j)) = 0
  simp [directedRectangularMatrix]

/-- The directed rectangular matrix vanishes between two right states. -/
@[simp] theorem directedRectangularMatrix_right_right
    {R : Type*} [Zero R]
    (M : Fin k → Fin l → R) (i j : Fin l) :
    directedRectangularMatrix M
        (Fin.natAdd k i) (Fin.natAdd k j) = 0 := by
  change directedRectangularMatrix M
    (finSumFinEquiv (Sum.inr i))
    (finSumFinEquiv (Sum.inr j)) = 0
  simp [directedRectangularMatrix]

end SymPlGH.Problem.GraphMatrix
