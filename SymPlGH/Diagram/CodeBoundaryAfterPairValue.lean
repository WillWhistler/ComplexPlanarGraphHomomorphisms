module

public import SymPlGH.Diagram.CodeGlueFourBoundaryCarrier
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Numeric value of a surviving boundary label

The proof-carrying boundary label after pair gluing has the same
natural-number value as the explicit two-position compression.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Encoding.IndexRemoval

/-- The number of a surviving boundary label after gluing a pair is its old number shifted down by
    the number of glued labels before it. -/
@[simp] theorem boundaryAfterPair_val
    (code : ShapeCode)
    (first second third : Fin code.boundaryCount)
    (h12 : first ≠ second) (h13 : first ≠ third)
    (h23 : second ≠ third) :
    (code.boundaryAfterPair first second third h12 h13 h23).val =
      compressTwo first.val second.val third.val :=
  removeTwoEquivOfDistinct_val first second h12
    ⟨third, h13.symm, h23.symm⟩

end SymPlGH.Diagram.ShapeCode
