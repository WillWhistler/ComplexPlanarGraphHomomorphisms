module

public import SymPlGH.Core.AffinePolynomialClosure
public import SymPlGH.Core.EvenMatrixAlgebra

public import SymPlGH.Core.Matrix.MatrixPolynomialUnitLocus

/-!
# Algebraic closedness of even matrix coordinates

Parity-preserving matrices satisfy explicit linear coordinate equations:
each entry between states of different parity is zero. Thus their
ambient coordinate set is closed under polynomial closure. This is the
variety-level foundation of the graded unit locus, independent of any
actual palette monoid or effective closure theorem.
-/

@[expose] public section

namespace SymPlGH

variable {F X : Type} [Field F] [Fintype X] [DecidableEq X]

/-- The explicit linear equations of the even matrix algebra. -/
def evenMatrixCoordinateSet (odd : X → Bool) : Set (X × X → F) :=
  {coordinates | ∀ i j, odd i ≠ odd j → coordinates (i, j) = 0}

omit [Fintype X] [DecidableEq X] in
/-- The coordinates of a matrix lie in the even coordinate set exactly when it is even. -/
@[simp] theorem mem_evenMatrixCoordinateSet_iff
    (odd : X → Bool) (A : Matrix X X F) :
    matrixCoordinates A ∈ evenMatrixCoordinateSet odd ↔
      EvenGradedMatrix odd A := Iff.rfl

end SymPlGH
