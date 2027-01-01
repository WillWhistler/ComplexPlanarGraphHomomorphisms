module

public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Product density for affine polynomial closure

A polynomial identity on a Cartesian product follows from its values
on the product of dense rational-point sets. This is the point-set
ingredient for lifting group laws on matrix points to coordinate-ring
identities: the two factors may be closed independently.
-/

@[expose] public section

namespace SymPlGH

variable {ι κ K : Type*} [CommRing K]

/-- Concatenate two affine-coordinate tuples. -/
def affineMerge (left : ι → K) (right : κ → K) : ι ⊕ κ → K :=
  Sum.elim left right

end SymPlGH
