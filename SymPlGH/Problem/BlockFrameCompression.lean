module

public import SymPlGH.Problem.BlockFramePalindrome
public import SymPlGH.Problem.UniformNeutralQuotient

/-!
# Compress the original home return into a joined frame

The range mask transports each endpoint label into one old home
block. The tied tensor then has the same value in every available
home block. The two fine fibre sizes and the number of home
blocks give the exact scalar of the compressed return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.BlockFrame

open Matrix
open scoped Classical Matrix BigOperators

variable {B V X : Type}

/-- The number of original blocks in a piece of a joined frame. -/
def pieceCount [Fintype B] (E : BlockFrame B V) (b : B) : ℕ :=
  (Finset.univ.filter (fun u => E.pieces.r b u)).card

variable [Fintype B] [Fintype V]

end SymPlGH.TwoSorted.BlockFrame
