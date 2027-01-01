module

public import SymPlGH.Statement.Defs

/-! Diagonal parity matrices and matrices that preserve parity. -/

@[expose] public section

namespace SymPlGH

open SymPlGH.Statement

variable {F X : Type} [Field F] [Fintype X] [DecidableEq X]

/-- The sign of a homogeneous basis state. -/
def gradedParitySign (odd : X → Bool) (x : X) : F :=
  if odd x then -1 else 1

omit [Fintype X] [DecidableEq X] in
/-- The parity sign squares to one. -/
@[simp] theorem gradedParitySign_sq (odd : X → Bool) (x : X) :
    gradedParitySign (F := F) odd x * gradedParitySign odd x = 1 := by
  cases h : odd x <;> simp [gradedParitySign, h]

/-- Parity as an ambient diagonal matrix. Membership in a palette's
operator family is a separate hypothesis. -/
def gradedParityMatrix (odd : X → Bool) : Matrix X X F :=
  Matrix.diagonal (gradedParitySign (F := F) odd)

/-- The graded parity matrix squares to the identity. -/
@[simp] theorem gradedParityMatrix_sq (odd : X → Bool) :
    (gradedParityMatrix (F := F) odd) * gradedParityMatrix odd = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [gradedParityMatrix, gradedParitySign_sq]
  · simp [gradedParityMatrix, hij]

/-- An even matrix has no coefficient between basis states of
different parity. -/
def EvenGradedMatrix (odd : X → Bool) (A : Matrix X X F) : Prop :=
  ∀ i j, odd i ≠ odd j → A i j = 0

end SymPlGH
