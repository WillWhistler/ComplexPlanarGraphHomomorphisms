module

public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.Finite.FiniteLinearWordSpan

/-!
# Short positive matrix-word samples for bounded features

The matrix representation of a positive generator word is carried to
its bounded monomial feature vector by the exact linear actions.
Consequently, at most `L` words of length at most `L` span every
positive-word feature vector, where `L` is the number of bounded
monomials. A supplied closure point is spanned by the same words.

The sample existence theorem is an existence statement; it is not a
polynomial-time basis builder and solves no coefficients or coordinates.
-/

@[expose] public section

namespace SymPlGH

variable {F X A : Type} [Field F] [Fintype X] [DecidableEq X]

/-- Evaluate a positive word of supplied matrix generators.
The empty word is the identity matrix. -/
def positiveMatrixWord (generators : A → Matrix X X F) :
    List A → Matrix X X F
  | [] => 1
  | a :: word => generators a * positiveMatrixWord generators word

end SymPlGH
