module

public import SymPlGH.Core.ParityMatrix

/-!
# Parity-weighted matrix composition

With diagonal parity matrix `ε`, multiplying the rows of `D` by their
parity signs gives `εD`. Composing `A` and `B` across a join with
this weight gives `A ε B`.
-/

@[expose] public section

namespace SymPlGH

variable {F X : Type} [Field F] [Fintype X] [DecidableEq X]

/-- The operator induced by a supplied two-slot coefficient array. -/
def gradedSpliceAction (odd : X → Bool)
    (D : Matrix X X F) : Matrix X X F :=
  gradedParityMatrix odd * D

/-- Adjacent `(-,+)` gluing inserts exactly one parity matrix. -/
def gradedSplice (odd : X → Bool)
    (A B : Matrix X X F) : Matrix X X F :=
  A * gradedParityMatrix odd * B

/-- The splice action of the identity is the parity matrix. -/
@[simp] theorem gradedSpliceAction_one (odd : X → Bool) :
    gradedSpliceAction (F := F) odd 1 =
      gradedParityMatrix odd := by
  simp [gradedSpliceAction]

/-- The splice action of the parity matrix is the identity. -/
@[simp] theorem gradedSpliceAction_parity (odd : X → Bool) :
    gradedSpliceAction odd (gradedParityMatrix (F := F) odd) = 1 := by
  exact gradedParityMatrix_sq odd

/-- The splice action is an involution. -/
@[simp] theorem gradedSpliceAction_twice (odd : X → Bool)
    (D : Matrix X X F) :
    gradedSpliceAction odd (gradedSpliceAction odd D) = D := by
  simp [gradedSpliceAction, ← Matrix.mul_assoc,
    gradedParityMatrix_sq]

/-- Splicing with the parity matrix on the left is the identity. -/
@[simp] theorem gradedSplice_parity_left (odd : X → Bool)
    (D : Matrix X X F) :
    gradedSplice odd (gradedParityMatrix odd) D = D := by
  simp [gradedSplice, gradedParityMatrix_sq]

/-- Splicing with the parity matrix on the right is the identity. -/
@[simp] theorem gradedSplice_parity_right (odd : X → Bool)
    (D : Matrix X X F) :
    gradedSplice odd D (gradedParityMatrix odd) = D := by
  simp [gradedSplice, Matrix.mul_assoc,
    gradedParityMatrix_sq]

/-- A plain identity coefficient array is the parity action, whereas
the parity coefficient array is the unit of the native splice. -/
@[simp] theorem gradedSplice_one_left (odd : X → Bool)
    (D : Matrix X X F) :
    gradedSplice odd 1 D = gradedSpliceAction odd D := by
  simp [gradedSplice, gradedSpliceAction]

/-- Splicing with the identity on the right multiplies by the parity matrix. -/
@[simp] theorem gradedSplice_one_right (odd : X → Bool)
    (D : Matrix X X F) :
    gradedSplice odd D 1 = D * gradedParityMatrix odd := by
  simp [gradedSplice]

end SymPlGH
