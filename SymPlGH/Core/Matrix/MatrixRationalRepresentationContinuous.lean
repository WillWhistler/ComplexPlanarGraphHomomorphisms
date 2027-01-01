module

public import SymPlGH.Core.AffineRationalTupleContinuous
public import SymPlGH.Core.Matrix.MatrixUnitPolynomialTopology
/-!
# Continuity from rational matrix-coordinate formulas

A matrix representation on a subgroup is continuous for the point-set
polynomial topologies if each output matrix entry has a supplied
rational formula in the input entries with one denominator nonzero
throughout the subgroup. This is the exact continuity check available
for a concrete quotient representation over the same coefficient
field. Finite coefficient-field extensions require a separate
restriction-of-scalars bridge.
-/

@[expose] public section

namespace SymPlGH

variable {K X Y : Type*} [Field K]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The coordinate map of a matrix subgroup into the nonzero locus of a denominator that never
    vanishes on it. -/
def matrixSubgroupToPolynomialNonzeroLocus
    (G : Subgroup (Matrix X X K)ˣ)
    (denominator : MvPolynomial (X × X) K)
    (hdenominator : ∀ g : G,
      MvPolynomial.eval
        (matrixCoordinates (g.1 : Matrix X X K))
        denominator ≠ 0) :
    G → polynomialNonzeroLocus denominator :=
  fun g => ⟨matrixCoordinates (g.1 : Matrix X X K),
    hdenominator g⟩

end SymPlGH
